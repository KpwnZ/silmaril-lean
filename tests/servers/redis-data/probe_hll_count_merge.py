#!/usr/bin/env python3
"""Probe ordinary commands on the pinned Redis image, independently of Lean."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
BAD_HEADER = {"error": "WRONGTYPE Key is not a valid HyperLogLog string value."}
CORRUPT = {"error": "INVALIDOBJ Corrupted HLL object detected"}
EMPTY = b"\x7f\xff"


def hll(payload, *, encoding=1, cache=0, reserved=b"\0\0\0"):
    return b"HYLL" + bytes([encoding]) + reserved + cache.to_bytes(8, "little") + payload


def dirty(client):
    info = bytes(client.request(b"INFO", b"persistence")["bulk"])
    return int(next(line.split(b":")[1] for line in info.splitlines()
                    if line.startswith(b"rdb_changes_since_last_save:")))


def expect(client, reply, *argv, changes=0):
    before = dirty(client)
    assert client.request(*argv) == reply, argv[:1]
    assert dirty(client) == before + changes, (argv[:1], changes)


def get(client, key):
    reply = client.request(b"GET", key)
    return None if reply is None else bytes(reply["bulk"])


def counts(client):
    expect(client, 0, b"PFCOUNT", b"missing")
    expect(client, 0, b"PFCOUNT", b"missing", b"missing")
    assert get(client, b"missing") is None

    # The largest valid cached integer, with an intentionally corrupt payload.
    cached = hll(b"\x7f", cache=2**63 - 1, reserved=b"abc")
    assert client.request(b"SET", b"cached", cached) == "OK"
    expect(client, 2**63 - 1, b"PFCOUNT", b"cached")
    expect(client, CORRUPT, b"PFCOUNT", b"cached", b"cached")
    assert get(client, b"cached") == cached

    sparse = hll(b"\x00\x7f\xfe", cache=2**63 + 0x010203, reserved=b"xyz")
    dense = hll(bytes(12288), encoding=0, cache=2**63 + 99)
    assert client.request(b"MSET", b"sparse", sparse, b"dense", dense) == "OK"
    expect(client, 0, b"PFCOUNT", b"sparse", b"dense", b"missing", b"sparse")
    assert get(client, b"sparse") == sparse and get(client, b"dense") == dense
    for key, original in [(b"sparse", sparse), (b"dense", dense)]:
        expect(client, 0, b"PFCOUNT", key, changes=1)
        assert get(client, key) == original[:8] + bytes(8) + original[16:]
        expect(client, 0, b"PFCOUNT", key)


def errors(client):
    assert client.request(b"LPUSH", b"list", b"x") == 1
    assert client.request(b"SET", b"bad", hll(EMPTY, encoding=0)) == "OK"
    for payload in [b"\x00", EMPTY + b"\x00", b"\x7f"]:
        corrupt = hll(payload, cache=2**63)
        assert client.request(b"SET", b"corrupt", corrupt) == "OK"
        expect(client, CORRUPT, b"PFCOUNT", b"corrupt")
        expect(client, CORRUPT, b"PFCOUNT", b"corrupt", b"list")
        expect(client, WRONG_TYPE, b"PFCOUNT", b"list", b"corrupt")
        expect(client, CORRUPT, b"PFMERGE", b"untouched", b"corrupt", b"bad")
        expect(client, BAD_HEADER, b"PFMERGE", b"untouched", b"bad", b"corrupt")
        assert get(client, b"corrupt") == corrupt and get(client, b"untouched") is None
    expect(client, BAD_HEADER, b"PFMERGE", b"bad", b"list")
    expect(client, WRONG_TYPE, b"PFMERGE", b"list", b"bad")
    expect(client, BAD_HEADER, b"PFCOUNT", b"bad")
    expect(client, WRONG_TYPE, b"PFCOUNT", b"list")
    assert client.request(b"LRANGE", b"list", b"0", b"-1") == [{"bulk": [120]}]
    assert get(client, b"bad") == hll(EMPTY, encoding=0)

    # A three-byte sparse payload accepted only via the SDS zero terminator.
    terminal = hll(b"\x40\xfe\x7f", cache=2**63)
    assert client.request(b"SET", b"terminal", terminal) == "OK"
    expect(client, 0, b"PFCOUNT", b"terminal", b"missing")
    expect(client, "OK", b"PFMERGE", b"from-terminal", b"terminal", changes=1)
    assert get(client, b"from-terminal") == hll(EMPTY, cache=2**63)
    assert get(client, b"terminal") == terminal


def merges(client):
    expect(client, "OK", b"PFMERGE", b"empty", changes=1)
    expect(client, "OK", b"PFMERGE", b"empty2", b"missing", b"missing", changes=1)
    for key in [b"empty", b"empty2"]:
        assert get(client, key) == hll(EMPTY, cache=2**63)

    dest = hll(b"\x84\x7f\xfe", cache=123, reserved=b"abc")  # rank 2 at index 0
    source = hll(b"\x80\x88\x7f\xfd", cache=456)  # ranks 1, 3 at indices 0, 1
    assert client.request(b"MSET", b"dest", dest, b"source", source) == "OK"
    expect(client, "OK", b"PFMERGE", b"dest", b"dest", b"source", b"source", changes=1)
    expected = hll(b"\x84\x88\x7f\xfd", cache=2**63 + 123, reserved=b"abc")
    assert get(client, b"dest") == expected and get(client, b"source") == source
    expect(client, "OK", b"PFMERGE", b"dest", changes=1)
    assert get(client, b"dest") == expected  # write effects even with identical bytes
    expect(client, CORRUPT, b"PFMERGE", b"dest", b"source", b"corrupt")
    assert get(client, b"dest") == expected and get(client, b"source") == source

    # The union is nonzero, so this ordinary result is outside the Lean PFCOUNT scope.
    before = dirty(client)
    estimate = client.request(b"PFCOUNT", b"dest", b"source")
    assert isinstance(estimate, int) and 0 < estimate < 456
    assert dirty(client) == before and get(client, b"dest") == expected
    assert get(client, b"source") == source

    dense_payload = bytes([0x41, 0x01, 0x00]) + bytes(12284) + bytes([0xCC])
    dense = hll(dense_payload, encoding=0, cache=777)
    assert client.request(b"SET", b"dense-source", dense) == "OK"
    expect(client, "OK", b"PFMERGE", b"dest", b"dense-source", changes=1)
    # Sparse rank 2 wins at index 0. Dense rank 5 wins at index 1.
    dense_union = bytes([0x42]) + dense_payload[1:]
    assert get(client, b"dest") == hll(dense_union, encoding=0, cache=2**63 + 123, reserved=b"abc")
    assert get(client, b"dense-source") == dense


def thresholds(client):
    assert client.request(b"CONFIG", b"SET", b"hll-sparse-max-bytes", b"21") == "OK"
    expect(client, 1, b"PFADD", b"threshold-source", b"", changes=2)
    source = get(client, b"threshold-source")
    assert source == hll(b"\x57\x31\x84\x68\xcc", cache=2**63)
    expect(client, "OK", b"PFMERGE", b"fits", b"threshold-source", changes=1)
    assert get(client, b"fits") == source
    assert client.request(b"CONFIG", b"SET", b"hll-sparse-max-bytes", b"20") == "OK"
    expect(client, "OK", b"PFMERGE", b"promotes", b"threshold-source", changes=1)
    payload = bytes(4453) + b"\x20" + bytes(12288 - 4454)
    assert get(client, b"promotes") == hll(payload, encoding=0, cache=2**63)
    expect(client, "OK", b"PFMERGE", b"fits", b"threshold-source", changes=1)
    assert get(client, b"fits") == source and get(client, b"threshold-source") == source


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-hll-count-merge-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            with connect(Path(directory) / "redis.sock") as connection:
                client = Client(connection)
                with client.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                    for scenario in (counts, errors, merges, thresholds):
                        scenario(client)
                        print(f"Redis 8.12.0 ordinary command probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
