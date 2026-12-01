#!/usr/bin/env python3
"""Independent Redis 8.12.0 B4 wire probes. Each suite starts a fresh pinned server."""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect
from probe_clocked_session import BAD_INTEGER, OUT_OF_RANGE, RecordedInput, emit, expect, request
from probe_wire_clocked_exec import bulk, time_ms


def error(message):
    return {"error": message}


def arity(name):
    return error(f"ERR wrong number of arguments for '{name}' command")


def interleaved(a, b, observer):
    expect(a, "OK", "SET", "k", "zero")
    expect(b, "OK", "SELECT", "1")
    expect(b, "OK", "SET", "k", "one")
    expect(a, "OK", "MULTI")
    expect(b, "OK", "MULTI")
    expect(a, "QUEUED", "SELECT", "1")
    expect(b, "QUEUED", "SELECT", "0")
    expect(a, "QUEUED", "GET", "k")
    expect(b, "QUEUED", "GET", "k")
    expect(a, "QUEUED", "SET", "from-a", "one")
    expect(b, "QUEUED", "SET", "from-b", "zero")
    for key in ("from-a", "from-b"):
        expect(observer, None, "GET", key)
    expect(a, ["OK", bulk(b"one"), "OK"], "EXEC")
    expect(observer, None, "GET", "from-b")
    expect(b, ["OK", bulk(b"zero"), "OK"], "EXEC")
    expect(a, bulk(b"one"), "GET", "from-a")
    expect(b, bulk(b"zero"), "GET", "from-b")
    expect(a, None, "GET", "from-b")
    expect(b, None, "GET", "from-a")
    expect(a, "OK", "MULTI")
    expect(a, "QUEUED", "GET", "from-a")
    expect(a, [bulk(b"one")], "EXEC")


def dirty(a, b, _observer):
    expect(a, error("ERR EXEC without MULTI"), "EXEC")
    expect(a, error("ERR DISCARD without MULTI"), "DISCARD")
    bad_exec = error("EXECABORT Transaction discarded because of: "
                     "wrong number of arguments for 'exec' command")
    expect(a, bad_exec, "EXEC", "extra")

    # Nested MULTI is a handler error. The already queued SELECT survives it.
    expect(a, "OK", "MULTI")
    expect(a, "QUEUED", "SELECT", "1")
    expect(a, error("ERR MULTI calls can not be nested"), "MULTI")
    expect(a, "QUEUED", "SET", "nested", "one")
    expect(a, ["OK", "OK"], "EXEC")
    expect(a, bulk(b"one"), "GET", "nested")
    expect(b, None, "GET", "nested")

    for (command, rejection, closing) in [
        (("SELECT",), arity("select"), ("EXEC",)),
        (("ECHO", "a", "b"), arity("echo"), ("EXEC",)),
        (("SET", "only-key"), arity("set"), ("EXEC",)),
        (("PEXPIRE", "never"), arity("pexpire"), ("EXEC",)),
        (("SILMARIL-B4-NO-SUCH-COMMAND",),
         error("ERR unknown command 'SILMARIL-B4-NO-SUCH-COMMAND'"), ("EXEC",)),
        (("MULTI", "extra"), arity("multi"), ("EXEC", "extra")),
        (("DISCARD", "extra"), arity("discard"), ("EXEC", "extra")),
    ]:
        expect(a, "OK", "MULTI")
        expect(a, "QUEUED", "SELECT", "0")
        expect(a, "QUEUED", "SET", "never", "before")
        expect(a, rejection, *command)
        expect(a, "QUEUED", "SET", "never", "after")
        expect(b, None, "GET", "never")
        expect(a, bad_exec if len(closing) > 1 else
               error("EXECABORT Transaction discarded because of previous errors."), *closing)
        expect(a, error("ERR EXEC without MULTI"), "EXEC")
        expect(a, None, "GET", "never")
        expect(a, bulk(b"one"), "GET", "nested")
        expect(a, "OK", "MULTI")
        expect(a, "QUEUED", "GET", "nested")
        expect(a, [bulk(b"one")], "EXEC")

    # Bad EXEC clears a clean queue too.
    expect(a, "OK", "MULTI")
    expect(a, "QUEUED", "SET", "never", "clean")
    expect(a, bad_exec, "EXEC", "extra")
    expect(a, None, "GET", "never")


def discard(a, b, _observer):
    for dirty_queue in (False, True):
        expect(a, "OK", "MULTI")
        expect(a, "QUEUED", "SELECT", "1")
        expect(a, "QUEUED", "SET", "discarded", "never")
        expect(b, "OK", "MULTI")
        expect(b, "QUEUED", "SET", "peer", "zero")
        if dirty_queue:
            expect(a, arity("get"), "GET")
            expect(a, "QUEUED", "SET", "discarded", "still-never")
        expect(a, "OK", "DISCARD")
        expect(a, error("ERR DISCARD without MULTI"), "DISCARD")
        expect(a, None, "GET", "discarded")
        expect(b, ["OK"], "EXEC")
        expect(a, bulk(b"zero"), "GET", "peer")
        expect(a, "OK", "MULTI")
        expect(a, [], "EXEC")
    expect(a, "OK", "SELECT", "1")
    expect(a, None, "GET", "discarded")


def handlers(a, b, observer):
    expect(a, "OK", "MULTI")
    for argv in (
        ("SELECT", "bad"), ("SELECT", "16"), ("PING", "too", "many"),
        ("GETRANGE", "k", "01", "0"), ("SUBSTR", "k", "0", "bad"),
        ("SETRANGE", "k", "+1", "value"), ("ZCOUNT", "k", "(bad", "0"),
        ("PEXPIRE", "k", "bad"), ("LPUSH", "list", "item"), ("GET", "list"),
        ("SELECT", "1"), ("SET", "k", "one"), ("PEXPIRE", "k", "600000"),
        ("PTTL", "k"), ("PEXPIRETIME", "k"),
    ):
        expect(a, "QUEUED", *argv)
    expect(b, None, "GET", "k")
    before = time_ms(request(observer, "TIME"))
    reply = request(a, "EXEC")
    after = time_ms(request(observer, "TIME"))
    assert reply[:-1] == [
        BAD_INTEGER, OUT_OF_RANGE, arity("ping"), BAD_INTEGER, BAD_INTEGER,
        BAD_INTEGER, error("ERR min or max is not a float"), BAD_INTEGER,
        1, error("WRONGTYPE Operation against a key holding the wrong kind of value"),
        "OK", "OK", 1, 600000,
    ], reply
    deadline = reply[-1]
    assert before + 600000 <= deadline <= after + 600000, (before, deadline, after)
    expect(a, deadline, "PEXPIRETIME", "k")
    expect(b, -2, "PEXPIRETIME", "k")
    expect(a, bulk(b"one"), "GET", "k")
    expect(a, "OK", "MULTI")
    expect(a, "QUEUED", "GET", "k")
    expect(a, [bulk(b"one")], "EXEC")
    emit(exec_time_interval_ms=[before, after], deadline_ms=deadline, in_exec_pttl_ms=600000)


def raw(client, payload):
    client.input.raw.clear()
    client.connection.sendall(payload)
    reply = client.read_reply()
    emit(client=client.name, wire=payload.decode("ascii"), raw_resp2=client.input.raw.decode("ascii"))
    return reply


def ingress(a, b, observer):
    expect(a, "OK", "MULTI")
    # Blank inline and zero-count RESP are consumed without dispatch.
    assert raw(a, b"\r\n*0\r\nPING\r\n") == "QUEUED"
    expect(a, ["PONG"], "EXEC")
    expect(a, "OK", "MULTI")
    expect(a, "QUEUED", "SET", "uncommitted", "never")
    assert raw(a, b"*1\r\n!0\r\n") == error("ERR Protocol error: expected '$', got '!'")
    assert a.input.read(1) == b""
    emit(client=a.name, observed="EOF after parser error")
    expect(b, None, "GET", "uncommitted")

    # Each frame fits the 1 MiB receive limit by itself. The second frame's
    # bytes plus the first command's retained argv exceed the receive limit.
    payload_size = 600_000
    expect(b, "OK", "MULTI")
    b.input.raw.clear()
    assert b.request(b"SET", b"buffered", b"x" * payload_size) == "QUEUED"
    emit(client=b.name, payload_bytes=payload_size, raw_resp2=b.input.raw.decode("ascii"))
    b.input.raw.clear()
    try:
        b.request(b"SET", b"buffered", b"y" * payload_size)
    except ValueError as err:
        assert str(err) == "incomplete Redis reply: b''", err
        observed = "EOF"
    except (ConnectionResetError, BrokenPipeError):
        observed = "connection closed while sending or reading"
    else:
        raise AssertionError("expected receive gate to close the connection")
    assert b.input.raw == b""
    emit(client=b.name, payload_bytes=payload_size, client_query_buffer_limit=1_048_576,
         observed=observed, raw_resp2="")
    expect(observer, None, "GET", "buffered")


SUITES = {func.__name__: func for func in (interleaved, dirty, discard, handlers, ingress)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=SUITES)
    args = parser.parse_args()
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    assert reference["release"] == "8.12.0" and runtime["platform"] == "linux/amd64"
    image = runtime["image"]
    identity = subprocess.check_output(["docker", "image", "inspect", image, "--format",
                                        "{{.Id}} {{.Os}}/{{.Architecture}}"], text=True).strip()
    emit(suite=args.suite, release=reference["release"], source=reference["server"],
         image=image, identity=identity)
    with TemporaryDirectory(prefix="redis-clocked-transaction-") as directory:
        flags = ["--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                 "--dir", "/probe", "--save", "", "--appendonly", "no"]
        if args.suite == "ingress":
            flags += ["--client-query-buffer-limit", "1048576"]
        emit(server_argv=["redis-server", *flags], network="host")
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", image, *flags,
        ], text=True, timeout=90).strip()
        try:
            with ExitStack() as stack:
                clients = []
                for name in ("A", "B", "observer"):
                    sock = stack.enter_context(connect(Path(directory) / "redis.sock"))
                    client = Client(sock)
                    client.input = RecordedInput(stack.enter_context(client.input))
                    client.name = name
                    clients.append(client)
                info = bytes(request(clients[2], "INFO", "server")["bulk"]).splitlines()
                assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                SUITES[args.suite](*clients)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL, timeout=10)
    emit(result="all assertions passed")


if __name__ == "__main__":
    main()
