#!/usr/bin/env python3
"""Compare the framed hash bridge with the pinned standalone Redis binary."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST
from check_hash import check_model, running_redis


def frame(argv):
    parts = [f"*{len(argv)}\r\n".encode()]
    for arg in argv:
        parts.extend((f"${len(arg)}\r\n".encode(), arg, b"\r\n"))
    return list(b"".join(parts))


def fixtures(key, absent, wrong_type):
    f, binary = b"\x00\xff\r\n", b"\xff\x00\r\n"
    basic = [
        (b"hSeT", key, f, b"01", b"", binary, f, b""),
        (b"HGET", key, f),
        (b"HMGET", key, b"", b"missing", f, b""),
        (b"HEXISTS", key, f),
        (b"HLEN", key),
        (b"HSTRLEN", key, b""),
        (b"HGETALL", key),
        (b"HKEYS", key),
        (b"HVALS", key),
        (b"HSETNX", key, f, b"unchanged"),
        (b"HSETNX", key, b"FIELDS", binary),
        (b"HMSET", b"", b"", binary, b"f", b"01"),
        (b"HGET", wrong_type, f),
        (b"HSET", wrong_type, f, binary),
        (b"HDEL", wrong_type, f),
    ]
    counted_and_cleanup = [
        (b"HSETEX", key, b"fxx", b"fIeLdS", b"1", f, binary),
        (b"HSETEX", key, b"FIELDS", b"1", f, b"unchanged", b"fNx"),
        (b"HSETEX", key, b"kEePtTl", b"FIELDS", b"2", b"FNX", b"FIELDS", b"EX", b"", b"FNX"),
        (b"HSETEX", key, b"FXX", b"KEEPTTL", b"FIELDS", b"1", absent, b"unchanged"),
        (b"HSETEX", key, b"FIELDS", b"2", b"FNX", binary, b"FNX", b"last", b"FXX", b"KEEPTTL"),
        (b"HSETEX", key, b"FIELDS", b"2", b"FXX", b"earlier", b"FXX", b"last"),
        (b"HSETEX", key, b"FIELDS", b"1", b"FNX", binary, b"KEEPTTL"),
        (b"HSETEX", wrong_type, b"FIELDS", b"1", f, binary, b"KEEPTTL"),
        (b"HGETDEL", wrong_type, b"FIELDS", b"1", f),
        (b"HGETDEL", absent, b"FIELDS", b"2", f, f),
        (b"hGeTdEl", key, b"fIeLdS", b"4", f, f, b"", b"missing"),
        (b"HDEL", b"", b"", b"f", b"f"),
        (b"HDEL", key, b"FIELDS", b"FNX", b"EX", b"FXX"),
        (b"HGET", key, f),
    ]
    rejected = [
        (b"HGET", key),
        (b"HGET", key, f, b"extra"),
        (b"HSET", key, f, binary, b"dangling"),
        (b"HMSET", key, f, binary, b"dangling"),
        (b"HDEL", key),
        (b"HGETDEL", key, b"FIELDS", b"0"),
        (b"HGETDEL", key, b"WRONG", b"0", f),
        (b"HGETDEL", key, b"FIELDS", b"2", f),
        (b"HGETDEL", key, b"FIELDS", b"1", f, b"extra"),
        (b"HGETDEL", key, b"FIELDS", b"9223372036854775807", f),
        (b"HSETEX", key, b"FIELDS", b"1", f),
        (b"HSETEX", key, b"FIELDS", b"2147483648", f, binary),
        (b"HSETEX", key, b"FIELDS", b"2147483647", f, binary),
        (b"HSETEX", key, b"FIELDS", b"2", f, binary, b"dangling"),
        (b"HSETEX", key, b"FIELDS", b"1", f, binary, b"extra"),
        (b"HSETEX", key, b"FIELDS", b"1", f, binary, b"FIELDS", b"1", f, binary),
        (b"HSETEX", key, b"FIELDS", b"1", f, binary, b"FNX", b"FNX"),
        (b"HSETEX", key, b"FNX", b"FIELDS", b"1", f, binary, b"FXX"),
        (b"HSETEX", key, b"KEEPTTL", b"FIELDS", b"1", f, binary, b"KEEPTTL"),
        (b"HSETEX", key, b"bogus", b"FIELDS", b"1", f, binary),
        (b"HSETEX", key, b"KEEPTTL", b"FNX", b"FIELDS", b"1"),
        (b"HSETEX", key, b"KEEPTTL", b"FNX", b"FIELDS", b"1", f, b"oops", b"bogus"),
    ]
    for word in (b"", b"0", b"-0", b"-1", b"+1", b"01", b"1\x00", b"9223372036854775808"):
        rejected.extend([
            (b"HGETDEL", key, b"FIELDS", word, f),
            (b"HSETEX", key, b"FIELDS", word, f, binary),
        ])
    # Exercise malformed writes against a populated hash and verify the next successful read.
    return ([(argv, "executed") for argv in basic]
            + [(argv, "rejected") for argv in rejected]
            + [(argv, "executed") for argv in counted_and_cleanup])


def lean_cases(fixtures, keys):
    with TemporaryDirectory(prefix="hash-argv-fixtures-") as directory:
        path = Path(directory) / "fixtures.json"
        path.write_text(json.dumps({"frames": [frame(argv) for argv, _ in fixtures],
                                    "keys": [list(key) for key in keys]}))
        result = subprocess.run(
            [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
             "-DwarningAsError=true", "--run", TEST / "HashArgvDifferential.lean", path],
            stdout=subprocess.PIPE, text=True, cwd=ROOT,
        )
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    observations = [json.loads(line) for line in result.stdout.splitlines()]
    for (argv, expected), case in zip(fixtures, observations, strict=True):
        assert case["kind"] == expected, (argv, expected, case)
        case["argv"] = [list(arg) for arg in argv]
    return observations


def main():
    shard = tomllib.loads((C1 / "experimental/hash-argv-coverage.toml").read_text())
    reference = json.loads((C1 / shard["reference"]).read_text())
    inventory = json.loads((C1 / shard["inventory"]).read_text())
    names = {row["name"] for row in inventory["commands"]
             if row["family"] == "hash" and "standalone-core" in row["profiles"]}
    assert reference["server"]["commit"] == shard["server_commit"] == inventory["server_commit"]
    assert reference["release"] == shard["release"] == inventory["release"]

    key, absent, wrong_type = b"\x00\xff", b"missing", b"wrongtype"
    keys = (key, b"", absent, wrong_type)
    cases = lean_cases(fixtures(key, absent, wrong_type), keys)
    observed = {bytes(case["argv"][0]).decode("ascii").lower()
                for case in cases if case["kind"] == "executed"}
    assert observed == set(shard["forms"]) <= names
    seed = [0, 255]
    setup = {"argv": [list(b"SET"), list(wrong_type), seed], "reply": {"exact": "OK"},
             "store": [{"key": list(k), "value": {"string": seed} if k == wrong_type else None}
                       for k in keys]}
    for encoding, config in (("listpack", ()), ("hashtable", ("--hash-max-listpack-entries", "0"))):
        with running_redis(reference, config) as path:
            check_model([setup, *cases], path, reference, {encoding.encode("ascii")})
        rejects = sum(case["kind"] == "rejected" for case in cases)
        print(f"Redis {reference['release']} {encoding}: matched {len(cases)} framed replies "
              f"and logical stores ({rejects} argv rejections)")


if __name__ == "__main__":
    main()
