#!/usr/bin/env python3
"""Compare finite clocked wire histories with the pinned standalone Redis runtime."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from check import C1, ROOT, TEST, Client, connect, score_bits


SOURCE = "215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2"
ERRORS = {
    "wrongType": "WRONGTYPE Operation against a key holding the wrong kind of value",
    "invalidInteger": "ERR value is not an integer or out of range",
    "offsetOutOfRange": "ERR offset is out of range",
    "stringTooLarge": "ERR string exceeds maximum allowed size (proto-max-bulk-len)",
    "integerOutOfRange": "ERR value is not an integer or out of range",
    "invalidExpireTime": "ERR invalid expire time in 'expire' command",
    "unsupportedOption": "ERR Unsupported option UNKNOWN",
}


def server_time(client):
    seconds, microseconds = (int(bytes(reply["bulk"])) for reply in client.request(b"TIME"))
    return seconds * 1000 + microseconds // 1000


def check_reply(actual, expected):
    if isinstance(expected, dict):
        if "binary64" in expected:
            actual = score_bits(actual)
        elif "handlerError" in expected:
            expected = {"error": ERRORS[expected["handlerError"]]}
    if isinstance(expected, list):
        assert isinstance(actual, list)
        for item, wanted in zip(actual, expected, strict=True):
            check_reply(item, wanted)
    else:
        assert actual == expected, (actual, expected)


def check_snapshot(client, retained):
    assert client.request(b"DBSIZE") == sum(entry["value"] is not None for entry in retained)
    for entry in retained:
        key = bytes(entry["key"])
        client.check_value(key, entry["value"])
        assert client.request(b"PEXPIRETIME", key) == entry["deadline"], entry


def compare_exact(client, deadline):
    fixture = json.loads(subprocess.check_output([
        "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", str(TEST / "WireClockedDifferential.lean"), str(deadline),
    ], cwd=ROOT, text=True))
    assert client.request(b"ZADD", b"sorted", b"0", b"\x00\xff\n") == 1
    for index, (frame, expected) in enumerate(zip(fixture["frames"], fixture["steps"], strict=True)):
        client.connection.sendall(bytes(frame))
        try:
            check_reply(client.read_reply(), expected["reply"])
            check_snapshot(client, expected["retained"])
        except AssertionError as error:
            raise AssertionError(f"frame {index}, {bytes(frame)!r}, {error}") from error
    check_snapshot(client, fixture["final"])
    return len(fixture["steps"])


def compare_time_brackets(client):
    key = b"timed"
    assert client.request(b"SET", key, b"value") == "OK"
    for name, argument, delta in [(b"EXPIRE", b"60", 60000), (b"PEXPIRE", b"60000", 60000)]:
        before = server_time(client)
        reply = client.request(name, key, argument)
        after = server_time(client)
        assert reply == 1
        deadline = client.request(b"PEXPIRETIME", key)
        assert before + delta <= deadline <= after + delta, (name, before, after, deadline)
        for query, project in [(b"PTTL", int), (b"TTL", lambda ms: (ms + 500) // 1000)]:
            before = server_time(client)
            reply = client.request(query, key)
            after = server_time(client)
            assert project(deadline - after) <= reply <= project(deadline - before)
    assert client.request(b"DEL", key) == 1


def compare_retention(client):
    # No live equality claim. Wait until the reference clock is strictly beyond
    # the timestamp, and use DBSIZE to observe retained keys without a lookup.
    assert client.request(b"FLUSHDB") == "OK"
    for key in (b"first", b"second"):
        assert client.request(b"SET", key, b"value") == "OK"
    deadline = server_time(client) + 500
    for key in (b"first", b"second"):
        assert client.request(b"PEXPIREAT", key, str(deadline).encode()) == 1
    for _ in range(200):
        if server_time(client) > deadline:
            break
        time.sleep(0.01)
    assert server_time(client) > deadline
    assert client.request(b"DBSIZE") == 2
    assert client.request(b"GET", b"first") is None
    assert client.request(b"DBSIZE") == 1
    assert client.request(b"DEL", b"second", b"second") == 0
    assert client.request(b"DBSIZE") == 0


def probe(path, release):
    with connect(path) as connection:
        client = Client(connection)
        with client.input:
            info = bytes(client.request(b"INFO", b"server")["bulk"]).split(b"\r\n")
            assert {f"redis_version:{release}".encode(), b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
            assert client.request(b"DEBUG", b"SET-ACTIVE-EXPIRE", b"0") == "OK"
            deadline = (server_time(client) // 1000 + 300) * 1000 + 500
            frames = compare_exact(client, deadline)
            compare_time_brackets(client)
            compare_retention(client)
            # Redis replies to these complete frames. They fall outside clean replay.
            assert client.request(b"PERSIST", b"k", b"extra") == {
                "error": "ERR wrong number of arguments for 'persist' command"}
            assert client.request(b"ZCOUNT", b"k", b"0.5", b"+inf") == 0
            return frames


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["server"]["commit"] == SOURCE and reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-wire-clocked-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--databases", "1",
            "--save", "", "--appendonly", "no", "--enable-debug-command", "local",
        ], text=True).strip()
        try:
            frames = probe(Path(directory) / "redis.sock", reference["release"])
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(f"Redis 8.12.0 matched {frames} framed replies and retained snapshots, "
          "relative-time brackets, and overdue retention")


if __name__ == "__main__":
    main()
