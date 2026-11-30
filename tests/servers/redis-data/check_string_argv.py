#!/usr/bin/env python3
"""Compare the StringArgv bridge and its documented boundaries with pinned Redis."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, Client, connect


MATCH = object()
NO_REPLY = object()
PING = b"PING\r\n"
BINARY = b"\0\xff\r\n"
KEY = b"\0\xff"
EMPTY = b""
LIST = b"list"
MIN = b"-9223372036854775808"
MAX = b"9223372036854775807"
ABSENT = b"absent"
FRESH = b"fresh"
STRINGS = {KEY: BINARY, EMPTY: EMPTY, b"keyword": b"GET", b"min": MIN, b"max": MAX, b"one": b"1",
           b"bad": b"01"}
KEYS = [*STRINGS, LIST, ABSENT, FRESH]
DEADLINE = 4102444800000


def error(text):
    return {"error": text}


def bulk(value):
    return {"bulk": list(value)}


SYNTAX = error("ERR syntax error")
INVALID_INTEGER = error("ERR value is not an integer or out of range")
WRONG_TYPE = error("WRONGTYPE Operation against a key holding the wrong kind of value")


@dataclass(frozen=True)
class Probe:
    argv: tuple[bytes, ...]
    kind: str
    redis_reply: object = MATCH
    changes: tuple[tuple[bytes, bytes | None], ...] = ()
    inline: bytes | None = None
    # Exact PEXPIRETIME before and after, on explicitly timed upstream probes.
    expiry: tuple[bytes, int, int] | None = None

    def wire(self):
        if self.inline is not None:
            return self.inline
        return f"*{len(self.argv)}\r\n".encode() + b"".join(
            f"${len(arg)}\r\n".encode() + arg + b"\r\n" for arg in self.argv
        )


def probes():
    cases = []

    def run(*argv, inline=None, expiry=None):
        cases.append(Probe(argv, "executed", inline=inline, expiry=expiry))

    def handler(*argv):
        cases.append(Probe(argv, "handlerError"))

    def arity(*argv):
        name = argv[0].lower().decode("ascii")
        cases.append(Probe(argv, f"wrongArity:{name}",
                           error(f"ERR wrong number of arguments for '{name}' command")))

    def reject(kind, *argv, reply=SYNTAX, changes=(), expiry=None, inline=None):
        cases.append(Probe(argv, kind, reply, changes, inline, expiry))

    run(b"gEtDeL", KEY, inline=b'gEtDeL "\\x00\\xff"\r\n')
    run(b"GETDEL", ABSENT)
    run(b"GETDEL", EMPTY)
    handler(b"GETDEL", LIST)
    run(b"GETSET", KEY, EMPTY)
    run(b"GETSET", ABSENT, BINARY)
    handler(b"GETSET", LIST, BINARY)
    run(b"GETEX", KEY)
    run(b"GETEX", KEY, expiry=(KEY, DEADLINE, DEADLINE))
    run(b"GETEX", ABSENT)
    handler(b"GETEX", LIST)
    run(b"SUBSTR", KEY, b"-3", b"-2")
    run(b"SUBSTR", KEY, b"0", b"-100")
    run(b"SUBSTR", KEY, b"-99", b"-100")
    run(b"SUBSTR", KEY, MIN, MAX)
    run(b"SUBSTR", KEY, MAX, MAX)
    run(b"SUBSTR", EMPTY, b"0", b"-1")
    run(b"SUBSTR", ABSENT, b"0", b"-1")
    handler(b"SUBSTR", LIST, b"0", b"-1")

    run(b"SETNX", ABSENT, EMPTY)
    run(b"SETNX", LIST, BINARY)
    run(b"MSETNX", ABSENT, BINARY)
    run(b"MSETNX", ABSENT, BINARY, FRESH, EMPTY, ABSENT, b"last")
    run(b"MSETNX", ABSENT, BINARY, LIST, EMPTY, FRESH, b"late")
    run(b"MSETNX", KEY, BINARY, ABSENT, EMPTY, KEY, b"last")
    run(b"MSETNX", *((ABSENT, b"first") * 17), FRESH, BINARY, ABSENT, b"last")
    arity(b"MSETNX")
    arity(b"MSETNX", ABSENT)
    arity(b"MSETNX", ABSENT, BINARY, KEY)
    arity(b"MSETNX", ABSENT, BINARY, FRESH, EMPTY, KEY)

    run(b"SET", KEY, EMPTY, b"gEt")
    run(b"SET", ABSENT, BINARY, b"GET")
    handler(b"SET", LIST, BINARY, b"GET")
    for options in ((b"NX",), (b"XX",), (b"IFEQ", BINARY), (b"IFNE", BINARY)):
        for key in (KEY, ABSENT, LIST):
            check = handler if key == LIST and options[0] in (b"IFEQ", b"IFNE") else run
            check(b"SET", key, b"new", *options)
            check = handler if key == LIST else run
            check(b"SET", key, b"new", b"gEt", *options)
            check(b"SET", key, b"new", *options, b"GET")
    run(b"SET", b"keyword", BINARY, b"IFEQ", b"GET")
    run(b"SET", b"keyword", BINARY, b"IFEQ", b"GET", b"GET")
    run(b"SET", b"keyword", BINARY, b"GET", b"IFEQ", b"GET")
    run(b"SET", EMPTY, BINARY, b"iFeQ", EMPTY)
    run(b"SET", b"one", BINARY, b"IFEQ", b"01")
    run(b"SET", b"one", BINARY, b"IFEQ", b"1")
    run(b"SET", KEY, b"a\0\xff", b"IFNE", BINARY,
        inline=b'SeT "\\x00\\xff" "a\\x00\\xff" iFnE "\\x00\\xff\\r\\n"\r\n')

    for command in (b"INCR", b"DECR"):
        run(command, ABSENT)
        handler(command, LIST)
        handler(command, b"bad")
        arity(command, LIST, b"01")
    run(b"INCRBY", ABSENT, MIN)
    run(b"INCRBY", b"min", MAX)
    run(b"DECRBY", b"max", MAX)
    run(b"DECRBY", ABSENT, b"0")
    handler(b"INCR", b"max")
    handler(b"DECR", b"min")
    handler(b"INCRBY", b"max", b"1")
    handler(b"DECRBY", b"min", b"1")
    handler(b"DECRBY", b"one", MIN)
    handler(b"DECRBY", LIST, MIN)
    handler(b"DECRBY", b"bad", MIN)
    handler(b"INCRBY", LIST, b"0")
    handler(b"DECRBY", LIST, b"0")
    for word in (EMPTY, b"+1", b"01", b"-0", b" 1", b"1 ", b"1.0", b"1\0", b"\xff",
                 b"9223372036854775808", b"-9223372036854775809"):
        handler(b"INCRBY", LIST, word)
        handler(b"DECRBY", LIST, word)
        handler(b"SUBSTR", LIST, word, b"0")
        handler(b"SUBSTR", LIST, b"0", word)
    arity(b"INCRBY", LIST, b"+1", b"extra")
    arity(b"DECRBY", LIST)
    arity(b"SUBSTR", LIST, b"+1", b"0", b"extra")
    arity(b"SET", KEY)
    arity(b"GETEX")
    arity(b"GETDEL", KEY, EMPTY)
    arity(b"GETSET", KEY)
    arity(b"SETNX", KEY)

    reject("missingCommand", reply=NO_REPLY, inline=b" \t\r\n")
    reject("plainSet", b"SET", KEY, b"new", reply="OK", changes=((KEY, b"new"),))
    reject("unsupportedCommand", b"GETRANGE", KEY, b"0", b"-1", reply=bulk(BINARY))
    for options in ((b"NX", b"XX"), (b"GET", b"IFEQ"), (b"IFEQ", BINARY, b"IFNE", BINARY),
                    (b"GET", b"NX", b"junk")):
        reject("setOptions", b"SET", LIST, b"new", *options)
    reject("getexOptions", b"GETEX", LIST, b"junk")
    reject("setOptions", b"SET", KEY, b"new", b"GET", b"GET", reply=bulk(BINARY),
           changes=((KEY, b"new"),))
    reject("setOptions", b"SET", ABSENT, b"new", b"NX", b"NX", reply="OK", changes=((ABSENT, b"new"),))
    reject("setOptions", b"SET", KEY, b"new", b"XX", b"XX", reply="OK", changes=((KEY, b"new"),))
    reject("setOptions", b"SET", KEY, b"new", b"IFEQ", b"unmatched", b"IFEQ", BINARY,
           reply="OK", changes=((KEY, b"new"),))
    reject("setOptions", b"SET", KEY, b"new", b"IFNE", BINARY, b"IFNE", b"unmatched",
           reply="OK", changes=((KEY, b"new"),))
    reject("setOptions", b"SET", KEY, b"new", b"GET\0suffix", reply=bulk(BINARY),
           changes=((KEY, b"new"),))
    reject("setOptions", b"SET", KEY, b"new", b"IFEQ\0suffix", BINARY,
           reply="OK", changes=((KEY, b"new"),))
    reject("setOptions", b"SET", KEY, b"new", b"IFDEQ", b"bad",
           reply=error("ERR must be exactly 16 hexadecimal characters"))
    reject("setOptions", b"SET", ABSENT, b"new", b"IFDNE", b"bad", reply="OK",
           changes=((ABSENT, b"new"),))

    reject("setOptions", b"SET", LIST, b"new", b"GET", b"NX", b"PX", b"0",
           reply=error("ERR invalid expire time in 'set' command"))
    reject("getexOptions", b"GETEX", ABSENT, b"EX", b"bad", reply=None)
    reject("getexOptions", b"GETEX", LIST, b"EX", b"bad", reply=WRONG_TYPE)
    reject("getexOptions", b"GETEX", KEY, b"EX", b"bad", reply=INVALID_INTEGER)
    reject("getexOptions", b"GETEX", KEY, b"PERSIST", reply=bulk(BINARY), expiry=(KEY, DEADLINE, -1))
    reject("getexOptions", b"GETEX", KEY, b"PXAT", b"1", reply=bulk(BINARY), changes=((KEY, None),),
           expiry=(KEY, DEADLINE, -2))
    reject("setOptions", b"SET", KEY, b"new", b"XX", b"KEEPTTL", reply="OK", changes=((KEY, b"new"),),
           expiry=(KEY, DEADLINE, DEADLINE))
    reject("setOptions", b"SET", KEY, b"new", b"XX", b"PXAT", b"1", reply="OK", changes=((KEY, None),),
           expiry=(KEY, DEADLINE, -2))

    reject("unsupportedCommand", b"INCRBYFLOAT", LIST, b"bad", reply=WRONG_TYPE)
    reject("unsupportedCommand", b"INCRBYFLOAT", ABSENT, b"nan", reply=error("ERR value is not a valid float"))
    reject("unsupportedCommand", b"INCRBYFLOAT", ABSENT, b"inf",
           reply=error("ERR increment would produce NaN or Infinity"))
    for operand, result in ((b"+1e-1", b"0.1"), (b"0.1234567890123456789", b"0.12345678901234568"),
                            (b"-1e-30", b"0")):
        reject("unsupportedCommand", b"INCRBYFLOAT", ABSENT, operand, reply=bulk(result),
               changes=((ABSENT, result),))
    reject("unsupportedCommand", b"INCREX", LIST, b"BYINT", b"bad",
           reply=error("ERR Increment is not an integer or out of range"))
    reject("unsupportedCommand", b"INCREX", b"max", b"BYINT", b"1", reply=[int(MAX), 0])
    reject("unsupportedCommand", b"MSETEX", b"2", ABSENT, b"first", ABSENT, b"last", b"NX", reply=1,
           changes=((ABSENT, b"last"),))
    reject("unsupportedCommand", b"MSETEX", b"2", ABSENT, b"first",
           reply=error("ERR wrong number of key-value pairs"))
    return cases


def form_id(argv):
    name = argv[0].lower().decode("ascii")
    if name != "set":
        return name
    tags = []
    index = 3
    while index < len(argv):
        tag = argv[index].lower().decode("ascii")
        tags.append(tag)
        index += 2 if tag in {"ifeq", "ifne"} else 1
    return "-".join([name, *sorted(tags, key=lambda tag: tag == "get")])


def check_profile(cases, shard, reference):
    inventory = json.loads((C1 / shard["inventory"]).read_text())
    bindings = tomllib.loads((C1 / shard["typed_family"]).read_text())
    rows = {row["name"]: row for row in inventory["commands"]}
    assert inventory["server_commit"] == shard["server_commit"] == reference["server"]["commit"]
    assert inventory["release"] == shard["release"] == reference["release"] == bindings["profile"]["release"]
    wanted = set(shard["admitted_forms"])
    assert wanted == {form["id"] for form in bindings["forms"]}
    covered = set()
    for case in cases:
        if case.kind not in {"executed", "handlerError"}:
            continue
        arity = rows[case.argv[0].lower().decode("ascii")]["arity"]
        assert len(case.argv) == arity if arity > 0 else len(case.argv) >= -arity
        if case.kind == "executed":
            covered.add(form_id(case.argv))
    assert covered == wanted, (wanted - covered, covered - wanted)


def model(cases, directory):
    fixture = directory / "samples.json"
    fixture.write_text(json.dumps({
        "wires": [list(case.wire()) for case in cases],
        "keys": [list(key) for key in KEYS],
        "strings": [[list(key), list(value)] for key, value in STRINGS.items()],
        "listKey": list(LIST),
        "listElement": list(BINARY),
    }))
    run = subprocess.run([
        os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", TEST / "StringArgvDifferential.lean", fixture,
    ], cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if run.returncode:
        raise SystemExit(run.stdout or run.returncode)
    return [json.loads(line) for line in run.stdout.splitlines()]


def check_redis(socket, reference, cases, expected):
    initial = {key: {"string": list(value)} for key, value in STRINGS.items()}
    initial[LIST] = {"list": [list(BINARY)]}
    initial_values = [initial.get(key) for key in KEYS]
    with connect(socket) as connection:
        client = Client(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        for index, (case, lean) in enumerate(zip(cases, expected, strict=True), 1):
            context = (index, case)
            assert lean["kind"] == case.kind, (*context, lean)
            if case.kind != "executed":
                assert lean["store"] == initial_values, (*context, lean)
            assert client.request(b"FLUSHDB") == "OK"
            assert client.request(b"MSET", *(arg for item in STRINGS.items() for arg in item)) == "OK"
            assert client.request(b"LPUSH", LIST, BINARY) == 1
            if case.expiry is not None:
                key, before, _ = case.expiry
                assert client.request(b"PEXPIREAT", key, str(before).encode()) == 1
                assert client.request(b"PEXPIRETIME", key) == before

            connection.sendall(case.wire() + PING)
            if case.redis_reply is not NO_REPLY:
                actual = client.read_reply()
                wanted = lean["reply"] if case.redis_reply is MATCH else case.redis_reply
                assert actual == wanted, (*context, actual, wanted)
            assert client.read_reply() == "PONG", context

            want_store = dict(zip(KEYS, lean["store"], strict=True))
            for key, value in case.changes:
                assert key in want_store
                want_store[key] = None if value is None else {"string": list(value)}
            for key in KEYS:
                actual = client.lookup(key)
                assert actual == want_store[key], (*context, key, actual, want_store[key])
            assert client.request(b"DBSIZE") == sum(value is not None for value in want_store.values()), context
            if case.expiry is not None:
                key, _, after = case.expiry
                assert client.request(b"PEXPIRETIME", key) == after, (*context, key)


def main():
    shard = tomllib.loads((C1 / "experimental/string-argv-coverage.toml").read_text())
    reference = json.loads((C1 / shard["reference"]).read_text())
    runtime = reference["runtime"]
    cases = probes()
    check_profile(cases, shard, reference)
    with TemporaryDirectory(prefix="redis-string-argv-") as path:
        directory = Path(path)
        expected = model(cases, directory)
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            check_redis(directory / "redis.sock", reference, cases, expected)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(f"Redis {reference['release']}: checked {len(cases)} replies, stores and suffixes "
          f"across {len(shard['admitted_forms'])} typed string forms and rejection boundaries")


if __name__ == "__main__":
    main()
