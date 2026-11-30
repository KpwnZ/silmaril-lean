#!/usr/bin/env python3
"""Check source anchors and probe clean typed EXEC on the pinned Redis runtime."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib

from check_timed_session import HERE, check_coverage, run_probe

OK = (b"+", b"OK")
QUEUED = (b"+", b"QUEUED")
WRONGTYPE = (b"-", b"WRONGTYPE Operation against a key holding the wrong kind of value")


def probe(a, b, release):
    version = f"redis_version:{release}".encode()
    a.expect(lambda reply: version in reply.splitlines(), "INFO", "server")

    a.expect(OK, "MULTI")
    for command in [
        ("LPUSH", "l", "x"),
        ("HSET", "h", "a", "1", "b", "2"),
        ("LLEN", "h"),
        ("HGETALL", "h"),
        ("SADD", "s", "m"),
        ("LPUSH", "l", "y"),
    ]:
        a.expect(QUEUED, *command)
    b.expect(0, "LLEN", "l")
    b.expect([], "HGETALL", "h")
    b.expect([], "SMEMBERS", "s")
    hash_orders = ([b"a", b"1", b"b", b"2"], [b"b", b"2", b"a", b"1"])
    batch = a.expect(lambda reply: reply in [
        [1, 2, WRONGTYPE, fields, 1, 2] for fields in hash_orders
    ], "EXEC")
    b.expect(2, "LLEN", "l")
    b.expect([b"y", b"x"], "LRANGE", "l", 0, -1)
    b.expect(lambda fields: fields in hash_orders, "HGETALL", "h")
    b.expect([b"m"], "SMEMBERS", "s")
    print(f"Mixed EXEC returned {batch!r}; both list writes, the hash, and the set survived")

    a.expect(OK, "MULTI")
    a.expect(QUEUED, "LPUSH", "rejected", "value")
    a.expect((b"-", b"ERR wrong number of arguments for 'lpush' command"), "LPUSH", "rejected")
    a.expect(lambda reply: reply[0] == b"-" and reply[1].startswith(b"EXECABORT "), "EXEC")
    b.expect(0, "LLEN", "rejected")
    a.expect(OK, "MULTI")
    a.expect([], "EXEC")
    print("Queue-time wrong arity aborted the batch; clean empty EXEC returned an empty array")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="pinned Redis source checkout")
    args = parser.parse_args()
    shard = tomllib.loads((HERE / "typed-exec.toml").read_text())
    reference = json.loads((HERE / shard["reference"]).read_text())

    check_coverage(args.source, shard, reference)
    commit = reference["server"]["commit"]
    for path, cases in shard["upstream_cases"].items():
        code = subprocess.check_output(["git", "-C", args.source, "show", f"{commit}:{path}"], text=True)
        for name in cases:
            if f"test {{{name}}}" not in code:
                raise ValueError(f"{path}: missing upstream test {name!r}")
    print("Pinned upstream test names verified")
    run_probe(reference, probe)


if __name__ == "__main__":
    main()
