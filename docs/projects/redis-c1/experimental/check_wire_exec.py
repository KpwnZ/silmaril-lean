#!/usr/bin/env python3
"""Check clean framed MULTI/EXEC against the pinned Redis source and runtime."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib

from check_timed_session import HERE, check_coverage, run_probe

OK = (b"+", b"OK")
QUEUED = (b"+", b"QUEUED")
WRONGTYPE = (b"-", b"WRONGTYPE Operation against a key holding the wrong kind of value")

MULTI = b"mUlTi\r\n"
FIFO = [
    b"rPush q x\r\n",
    b"*4\r\n$4\r\nHSET\r\n$1\r\nh\r\n$1\r\nf\r\n$1\r\nv\r\n",
    b"LLEN h\r\n",
    b"*6\r\n$7\r\nHGETDEL\r\n$1\r\nh\r\n$6\r\nFIELDS\r\n$1\r\n2\r\n$1\r\nf\r\n$1\r\nf\r\n",
    b"SADD s a b\r\n",
    b"RPUSH q y\r\n",
]
EXEC = b"*1\r\n$4\r\neXeC\r\n"


def send(client, frame, expected):
    client.connection.sendall(frame)
    observed = client.read_reply(frame)
    if observed != expected:
        raise AssertionError(f"{frame!r}: expected {expected!r}, observed {observed!r}")
    return observed


def probe(a, b, release):
    version = f"redis_version:{release}".encode()
    a.expect(lambda info: version in info.splitlines() and b"redis_mode:standalone" in info.splitlines(),
             "INFO", "server")
    send(a, b"LLEN q\r\n", 0)
    send(a, MULTI, OK)
    for frame in FIFO:
        send(a, frame, QUEUED)
    before = send(b, b"LLEN q\r\n", 0)
    b.expect(0, "EXISTS", "h", "s")
    batch = send(a, EXEC, [1, 1, WRONGTYPE, [b"v", None], 2, 2])
    after = send(b, b"LLEN q\r\n", 2)
    send(a, b"SCARD s\r\n", 2)
    b.expect([b"x", b"y"], "LRANGE", "q", 0, -1)
    b.expect(0, "EXISTS", "h")
    b.expect(lambda members: sorted(members) == [b"a", b"b"], "SMEMBERS", "s")
    b.expect(2, "DBSIZE")
    print(f"LLEN before and after EXEC: {before}, {after}; EXEC: {batch!r}")
    print("Final database: q=[x, y], s={a, b}, h absent, DBSIZE=2")

    send(a, b"MULTI\r\n", OK)
    send(a, b"EXEC\r\n", [])
    b.expect(2, "DBSIZE")
    print("Clean empty EXEC returned an empty array")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="pinned Redis source checkout")
    args = parser.parse_args()
    shard = tomllib.loads((HERE / "wire-exec.toml").read_text())
    reference = json.loads((HERE / shard["reference"]).read_text())

    check_coverage(args.source, shard, reference)
    commit = reference["server"]["commit"]
    for path, cases in shard["upstream_cases"].items():
        source = subprocess.check_output(["git", "-C", args.source, "show", f"{commit}:{path}"], text=True)
        for case in cases:
            if f"test {{{case}}}" not in source:
                raise ValueError(f"{path}: missing upstream test {case!r}")
    print(f"Upstream test names verified at {commit}")
    print(f"Redis {reference['release']} on {reference['runtime']['image']}")
    run_probe(reference, probe)


if __name__ == "__main__":
    main()
