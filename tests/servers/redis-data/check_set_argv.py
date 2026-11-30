#!/usr/bin/env python3
"""Check the SetArgv bridge against pinned Redis using its actual reply choices."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, connect
from check_sets import SetClient, choice_from, form_id


@dataclass(frozen=True)
class Probe:
    argv: tuple[bytes, ...]
    kind: str
    # Documented differences have explicit expected (Redis, Lean) replies.
    boundary: tuple | None = None
    inline: bytes | None = None

    def wire(self):
        if self.inline is not None:
            return self.inline
        return f"*{len(self.argv)}\r\n".encode() + b"".join(
            f"${len(arg)}\r\n".encode() + arg + b"\r\n" for arg in self.argv
        )


def probes():
    key, empty, bin_member = b"\0\xff", b"", b"\0\r\n\xff"
    nums, tag_key, dst, wrong, missing = b"nums", b"LIMIT", b"dst", b"wrongtype", b"missing"
    lower, upper = b"-9223372036854775808", b"9223372036854775807"
    cases = []

    def run(*argv, inline=None):
        cases.append(Probe(argv, "executed", inline=inline))

    def reject(*argv, boundary=None):
        cases.append(Probe(argv, "rejected", boundary))

    def wrongtype(*argv):
        cases.append(Probe(argv, "handler error"))

    run(b"sAdD", nums, b"1", b"2", b"3", b"2")
    run(b"SADD", key, bin_member, empty, b"01", b"1", bin_member)
    run(b"SADD", empty, b"1", b"2")
    run(b"SADD", tag_key, b"1")
    run(b"SCARD", key)
    run(b"SISMEMBER", key, bin_member)
    run(b"SISMEMBER", key, b"01")
    run(b"SISMEMBER", key, empty, inline=b'sIsMeMbEr "\\x00\\xff" ""\r\n')
    run(b"SMISMEMBER", key, empty, b"absent", bin_member, empty)
    run(b"SMISMEMBER", missing, bin_member, empty)
    run(b"SMEMBERS", key)
    run(b"SMEMBERS", nums)
    run(b"SMEMBERS", missing)
    run(b"SREM", key, b"absent", b"01", b"01")
    run(b"SMOVE", key, empty, bin_member)
    run(b"SMOVE", missing, wrong, empty)
    wrongtype(b"SMOVE", key, wrong, b"absent")
    wrongtype(b"SADD", wrong, bin_member)

    run(b"SDIFF", nums, empty, tag_key)
    run(b"SINTER", nums, empty, nums)
    run(b"SUNION", key, empty, key, missing)
    wrongtype(b"SINTER", missing, wrong)
    run(b"SDIFFSTORE", dst, nums, tag_key)
    wrongtype(b"SINTERSTORE", dst, missing, wrong)
    run(b"SINTERSTORE", dst, nums, empty)
    run(b"SUNIONSTORE", dst, key, dst)
    run(b"SUNIONSTORE", empty, empty, key)
    run(b"SDIFFSTORE", dst, dst, dst)

    run(b"SDIFFCARD", b"2", nums, tag_key)
    run(b"SDIFFCARD", b"2", nums, tag_key, b"lImIt", b"1")
    run(b"SINTERCARD", b"2", nums, tag_key)
    run(b"SINTERCARD", b"2", nums, nums, b"LIMIT", b"1", b"lImIt", b"0")
    run(b"SUNIONCARD", b"3", key, empty, missing)
    run(b"SUNIONCARD", b"2", key, empty, b"LIMIT", upper, b"LIMIT", b"1")
    wrongtype(b"SUNIONCARD", b"2", nums, wrong, b"LIMIT", b"1")

    run(b"SRANDMEMBER", nums)
    run(b"SRANDMEMBER", nums, b"-7")
    run(b"SRANDMEMBER", key, b"1")
    run(b"SRANDMEMBER", key, upper)
    run(b"SRANDMEMBER", key, b"0")
    run(b"SRANDMEMBER", missing)
    run(b"SRANDMEMBER", missing, b"-1")
    run(b"SPOP", missing)
    run(b"SPOP", missing, b"3")
    run(b"SPOP", empty, b"0")
    run(b"SPOP", empty, b"2")
    run(b"SPOP", empty)
    run(b"SPOP", empty, upper)
    wrongtype(b"SPOP", wrong, b"0")
    wrongtype(b"SRANDMEMBER", wrong, b"0")

    reject(b"SADD", key)
    reject(b"SCARD", key, b"extra")
    reject(b"SMOVE", key, empty)
    reject(b"SPOP")
    reject(b"SPOP", wrong, b"-1", b"extra")
    reject(b"SRANDMEMBER", wrong, lower, b"extra")
    reject(b"SPOP", wrong, b"-1")
    reject(b"SRANDMEMBER", wrong, lower)
    for word in (empty, b"+1", b"00", b"-0", b" 1", b"1 ", b"1\0", b"9223372036854775808"):
        reject(b"SPOP", wrong, word)
    reject(b"SRANDMEMBER", wrong, b"-9223372036854775809")
    reject(b"SRANDMEMBER", wrong, b"\xff")
    reject(b"SINTERCARD", b"bad")
    reject(b"SINTERCARD", b"bad", wrong)
    reject(b"SINTERCARD", b"0", wrong)
    reject(b"SDIFFCARD", upper, wrong)
    reject(b"SUNIONCARD", b"2", wrong)
    reject(b"SUNIONCARD", b"1", wrong, b"LIMIT")
    reject(b"SDIFFCARD", b"1", wrong, b"limit", b"-1", b"LIMIT", b"0")
    reject(b"SINTERCARD", b"1", wrong, b"LIMIT", b"01", b"junk")
    reject(b"SUNIONCARD", b"1", wrong, b"LIMIT", b"9223372036854775808")
    reject(b"SDIFFCARD", b"1", wrong, b"junk", b"bad")
    syntax = {"error": "ERR syntax error"}
    reject(b"SINTERCARD", b"1", nums, b"LIMIT\0suffix", b"1", boundary=(1, syntax))
    reject(b"SUNIONCARD", b"1", missing, b"APPROX", boundary=(0, syntax))
    reject(b"SSCAN", missing, b"0", boundary=([{"bulk": [48]}, []],
                                            {"error": "unsupported command"}))
    return cases, [key, empty, nums, tag_key, dst, wrong, missing]


def collect(path, cases, keys, reference, encodings):
    samples, observations = [], []
    with connect(path) as connection:
        client = SetClient(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        assert client.request(b"SET", b"wrongtype", b"\0\xff") == "OK"
        for index, case in enumerate(cases):
            wire = case.wire()
            connection.sendall(wire + b"PING\r\n")
            reply = client.read_reply()
            assert client.read_reply() == "PONG", (index, case)
            if index < len(encodings):
                actual = bytes(client.request(b"OBJECT", b"ENCODING", case.argv[1])["bulk"]).decode()
                assert actual == encodings[index], (actual, encodings[index])
            store = [{"key": list(key), "value": client.lookup(key)} for key in keys]
            assert client.request(b"DBSIZE") == sum(item["value"] is not None for item in store)
            samples.append({"wire": list(wire), "choice": choice_from(reply)})
            observations.append({"reply": reply, "store": store})
    return samples, observations


def check_profile(cases, shard, reference):
    inventory = json.loads((C1 / shard["inventory"]).read_text())
    typed = tomllib.loads((C1 / shard["typed_family"]).read_text())
    assert inventory["server_commit"] == shard["server_commit"] == reference["server"]["commit"]
    assert inventory["release"] == shard["release"] == reference["release"] == typed["profile"]["release"]
    rows = {row["name"]: row for row in inventory["commands"] if row["family"] == "set"}
    assert set(shard["forms"]) == {form["inventory_entry"] for form in typed["forms"]}
    assert set(shard["excluded_commands"]) == set(rows) - set(shard["forms"])
    covered = set()
    for case in cases:
        if case.kind == "rejected":
            continue
        name = case.argv[0].decode("ascii").lower()
        arity = rows[name]["arity"]
        assert len(case.argv) == arity if arity > 0 else len(case.argv) >= -arity
        covered.add(form_id(name, case.argv))
    assert covered == {form["id"] for form in typed["forms"]}


def check_run(cases, keys, reference, config):
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-set-argv-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
            "--set-max-intset-entries", str(config["set_max_intset_entries"]),
            "--set-max-listpack-entries", str(config["set_max_listpack_entries"]),
        ], text=True).strip()
        try:
            samples, observations = collect(Path(directory) / "redis.sock", cases, keys, reference,
                                            config["first_encodings"])
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
        fixture = Path(directory) / "samples.json"
        fixture.write_text(json.dumps({"samples": samples, "keys": [list(key) for key in keys]}))
        run = subprocess.run([
            os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
            "--run", TEST / "SetArgvDifferential.lean", fixture,
        ], cwd=ROOT, stdout=subprocess.PIPE, text=True)
        if run.returncode:
            raise SystemExit(run.stdout or run.returncode)
    modeled = map(json.loads, run.stdout.splitlines())
    for index, (case, actual, expected) in enumerate(zip(cases, observations, modeled, strict=True), 1):
        assert expected["kind"] == case.kind, (index, case, expected)
        for item in expected["store"]:
            value = item["value"]
            if value is not None and "set" in value:
                value["set"].sort()
        assert actual["store"] == expected["store"], (index, case, actual, expected)
        if case.boundary is None:
            assert actual["reply"] == expected["reply"], (index, case, actual, expected)
        else:
            assert (actual["reply"], expected["reply"]) == case.boundary, (index, case, actual, expected)
    print(f"Redis {reference['release']}, {config['name']}: checked {len(cases)} replies, stores and suffixes")


def main():
    shard = tomllib.loads((C1 / "experimental/set-argv-coverage.toml").read_text())
    reference = json.loads((C1 / shard["reference"]).read_text())
    cases, keys = probes()
    check_profile(cases, shard, reference)
    for config in shard["empirical"]["configuration"]:
        check_run(cases, keys, reference, config)


if __name__ == "__main__":
    main()
