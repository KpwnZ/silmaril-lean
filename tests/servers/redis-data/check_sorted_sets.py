#!/usr/bin/env python3
"""Compare the sorted-set handler with the pinned Redis runtime in two encodings."""

import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, Client, connect


def arg_bytes(arg):
    if isinstance(arg, list):
        return bytes(arg)
    value, = struct.unpack(">d", struct.pack(">Q", arg["binary64"]))
    prefix = b"(" if arg["exclusive"] else b""
    return prefix + repr(value).encode("ascii")


def score_bits(reply):
    value = float(bytes(reply["bulk"]))
    if value == 0:
        return {"binary64": 0}
    bits, = struct.unpack(">Q", struct.pack(">d", value))
    return {"binary64": bits}


def normalize_reply(actual, expected):
    if isinstance(expected, dict) and "binary64" in expected:
        return score_bits(actual)
    if isinstance(expected, list) and isinstance(actual, list) and len(actual) == len(expected):
        return [normalize_reply(item, target) for item, target in zip(actual, expected, strict=True)]
    return actual


def pairs(flat):
    assert isinstance(flat, list) and len(flat) % 2 == 0, flat
    return [[member, score] for member, score in zip(flat[::2], flat[1::2], strict=True)]


def check_bindings(cases, reference):
    bindings = tomllib.loads((C1 / "sorted-set-bindings.toml").read_text())
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    rows = {row["name"]: row for row in inventory["commands"] if row["family"] == "sorted-set"}
    areas = tomllib.loads((C1 / bindings["coverage_ledger"]).read_text())["area"]
    forms = bindings["forms"]
    names = [form["inventory_entry"] for form in forms]
    deferred = [name for group in bindings["remaining"] for name in group["entries"]]
    assert set(names) == {bytes(case["argv"][0]).decode("ascii").lower() for case in cases}
    assert len(names + deferred) == len(set(names + deferred))
    assert set(names + deferred) == set(rows)
    assert bindings["profile"]["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    assert bindings["status"] == "experimental" and bindings["upstream_refinement"] == "unproved"
    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    for form in forms:
        row = rows[form["inventory_entry"]]
        assert bindings["profile"]["inventory_profile"] in row["profiles"]
        assert row["source"] in form["redis_source"]
        area = areas[form["area"]]
        assert row["family"] in area["families"] and bindings["batch"] == area["batch"]
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in source)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")


def lookup(client, key, expected, encoding):
    if not isinstance(expected, dict) or "sortedSet" not in expected:
        return client.lookup(key)
    assert client.request(b"TYPE", key) == "zset", key
    assert client.request(b"OBJECT", b"ENCODING", key) == {"bulk": list(encoding)}, key
    actual = client.request(b"ZRANGE", key, b"0", b"-1", b"WITHSCORES")
    return {"sortedSet": normalize_reply(pairs(actual), expected["sortedSet"])}


def check_model(cases, path, version, encoding):
    with connect(path) as connection:
        client = Client(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{version}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        assert client.request(b"SET", b"s", b"\x00\xff") == "OK"
        assert client.request(b"RPUSH", b"l", b"", b"\r\n") == 2
        for index, case in enumerate(cases, 1):
            argv = [arg_bytes(arg) for arg in case["argv"]]
            actual = client.request(*argv)
            if argv[0] == b"ZRANGE" and b"WITHSCORES" in argv[4:] and isinstance(actual, list):
                actual = pairs(actual)
            assert normalize_reply(actual, case["reply"]) == case["reply"], (
                encoding, index, argv, actual, case["reply"],
            )
            count = sum(item["value"] is not None for item in case["store"])
            assert client.request(b"DBSIZE") == count, (encoding, index, argv)
            for item in case["store"]:
                key, expected = bytes(item["key"]), item["value"]
                actual = lookup(client, key, expected, encoding)
                assert actual == expected, (encoding, index, argv, key, actual, expected)

        # The logical observation projects away the encoding-dependent sign.
        assert client.request(b"ZADD", b"zero-sign", b"-0", b"m") == 1
        assert client.request(b"ZADD", b"zero-sign", b"CH", b"0", b"m") == 0
        raw = b"-0" if encoding == b"btree" else b"0"
        assert client.request(b"ZSCORE", b"zero-sign", b"m") == {"bulk": list(raw)}


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    result = subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
         "-DwarningAsError=true", "--run", TEST / "SortedSetsDifferential.lean"],
        stdout=subprocess.PIPE, text=True, cwd=ROOT,
    )
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    cases = [json.loads(line) for line in result.stdout.splitlines()]
    check_bindings(cases, reference)
    for encoding, limit in [(b"listpack", "128"), (b"btree", "0")]:
        with TemporaryDirectory(prefix="redis-sorted-sets-") as directory:
            container = subprocess.check_output([
                "docker", "run", "--rm", "-d", "--network", "host",
                "--platform", runtime["platform"], "--entrypoint", "redis-server",
                "--user", f"{os.getuid()}:{os.getgid()}",
                "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
                "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                "--save", "", "--appendonly", "no", "--zset-max-listpack-entries", limit,
            ], text=True).strip()
            try:
                check_model(cases, Path(directory) / "redis.sock", reference["release"], encoding)
            finally:
                subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
        print(f"Redis {reference['release']} {encoding.decode()}: matched replies and stores "
              f"after {len(cases)} steps, and checked the stored zero sign")


if __name__ == "__main__":
    main()
