#!/usr/bin/env python3
"""Compare decoded timed counted hash steps with the pinned Redis runtime."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time
import tomllib

from check import C1, ROOT, TEST, Client, connect
from check_hash import bulk_array, pairs, running_redis
from check_hash_deadlines import WRONG_TYPE, fields, integer, millis


OTHER = b"unselected-key"
OTHER_VALUE = b"frame"
SNAPSHOT_EXPIRY = b"""
local clock = redis.call('TIME')
local ms = clock[1] * 1000 + math.floor(clock[2] / 1000)
local pos = tonumber(table.remove(ARGV, 1))
local offset = tonumber(table.remove(ARGV, 1))
table.insert(ARGV, 2, KEYS[1])
local deadline = ms + offset
ARGV[pos] = string.format('%.0f', deadline)
return {redis.call(unpack(ARGV)), deadline}
"""


def lean_cases():
    output = subprocess.check_output(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", TEST / "HashCountedDeadlinesDifferential.lean"],
        cwd=ROOT, text=True,
    )
    return [json.loads(line) for line in output.splitlines()]


def at_snapshot(client, argv, deadline_index, offset=0):
    # TIME and the inner command use the same cached snapshot.
    return client.request(b"EVAL", SNAPSHOT_EXPIRY, b"1", argv[1],
                          integer(deadline_index + 1), integer(offset), argv[0], *argv[2:])


def seed(client, key, bindings, now):
    if bindings == "wrong-type":
        assert client.request(b"SET", key, b"*") == "OK"
        return
    if not bindings:
        return
    entries = [bytes(item) for name, value, _ in bindings for item in (name, value)]
    assert client.request(b"HSET", key, *entries) == len(bindings)
    assert client.request(b"OBJECT", b"ENCODING", key) == {"bulk": list(b"listpack")}
    stale_at = 0
    for name, _, deadline in bindings:
        if deadline is None:
            continue
        argv = (b"HPEXPIREAT", key, integer(deadline), *fields(bytes(name)))
        if deadline < now:
            reply, actual_deadline = at_snapshot(client, argv, 2, offset=100)
            stale_at = max(stale_at, actual_deadline)
        else:
            reply = client.request(*argv)
        assert reply == [1]
    if stale_at:
        end = time.monotonic() + 5
        while millis(client.request(b"TIME")) <= stale_at:
            assert time.monotonic() < end, "Timed out waiting for a seeded deadline"
            time.sleep(0.005)
    assert client.request(b"HLEN", key) == len(bindings)


def execute(client, argv, now):
    # RESP2 preserves array null positions through Redis's Lua reply conversion.
    if b"PXAT" in argv[2:4]:
        deadline_index = argv.index(b"PXAT", 2) + 1
        if argv[deadline_index] == integer(now):
            return at_snapshot(client, argv, deadline_index)[0]
    return client.request(*argv)


def check_slot(client, key, expected, selected, now):
    if expected == "wrong-type":
        assert client.request(b"GET", key) == {"bulk": [42]}
        return None
    if not expected:
        assert client.request(b"EXISTS", key) == 0
        return None

    encoding = bytes(client.request(b"OBJECT", b"ENCODING", key)["bulk"])
    assert encoding in {b"listpack", b"listpackex"}, encoding
    assert client.request(b"HLEN", key) == len(expected)
    # Inspect physically stored values, including stale ones. Restore ordinary
    # access before reading TTLs or issuing another modeled command.
    assert client.request(b"DEBUG", b"SET-ALLOW-ACCESS-EXPIRED", b"1") == "OK"
    try:
        actual = dict(pairs(bulk_array(client.request(b"HGETALL", key))))
    finally:
        assert client.request(b"DEBUG", b"SET-ALLOW-ACCESS-EXPIRED", b"0") == "OK"
    wanted = {bytes(name): bytes(value) for name, value, _ in expected}
    assert actual == wanted, (actual, wanted)
    deadlines = {bytes(name): deadline for name, _, deadline in expected}
    names = sorted(set(deadlines) | {bytes(name) for name in selected})
    wanted_times = [
        -2 if name not in deadlines else
        -1 if deadlines[name] is None else
        -2 if deadlines[name] < now else deadlines[name]
        for name in names
    ]
    actual_times = client.request(b"HPEXPIRETIME", key, *fields(*names))
    assert actual_times == wanted_times, (actual_times, wanted_times)
    return encoding


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--redis-source", type=Path, help="verify pinned files in this source tree")
    args = parser.parse_args()
    shard = C1 / "experimental/counted-hash-deadlines.toml"
    ledger = tomllib.loads(shard.read_text())
    reference = json.loads((shard.parent / ledger["reference"]).read_text())
    assert ledger["source"]["commit"] == reference["server"]["commit"]
    if args.redis_source:
        for path, digest in ledger["source"]["sha256"].items():
            assert sha256((args.redis_source / path).read_bytes()).hexdigest() == digest, path
        print(f"Verified {len(ledger['source']['sha256'])} pinned Redis source and test files")
    cases = lean_cases()
    config = ("--enable-debug-command", "yes", "--hash-max-template-entries", "0",
              "--hash-max-listpack-entries", "512", "--hash-max-listpack-value", "64")
    encodings = set()
    with running_redis(reference, config) as path, connect(path) as connection:
        client = Client(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        assert client.request(b"DEBUG", b"SET-ACTIVE-EXPIRE", b"0") == "OK"
        for case in cases:
            argv = [bytes(arg) for arg in case["argv"]]
            key = argv[1]
            try:
                assert client.request(b"DEL", key) in (0, 1)
                assert client.request(b"SET", OTHER, OTHER_VALUE) == "OK"
                seed(client, key, case["initial"], case["now"])
                actual = execute(client, argv, case["now"])
                wanted = WRONG_TYPE if case["reply"] == {"error": "wrongType"} else case["reply"]
                assert actual == wanted, (actual, wanted)
                encoding = check_slot(client, key, case["next"], case["selected"], case["now"])
                if encoding is not None:
                    encodings.add(encoding)
                assert client.request(b"GET", OTHER) == {"bulk": list(OTHER_VALUE)}
            except AssertionError as error:
                raise AssertionError(case["name"], *error.args) from error
    assert encodings == {b"listpack", b"listpackex"}, encodings
    print(f"Redis {reference['release']} listpack/listpackex: matched {len(cases)} Lean replies and states")


if __name__ == "__main__":
    main()
