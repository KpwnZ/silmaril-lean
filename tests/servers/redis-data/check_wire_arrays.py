#!/usr/bin/env python3
"""Compare bounded sparse-array framing and clean EXEC with pinned Redis OSS."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_wire_bitmaps import check_store


def send(client, frames, count):
    client.connection.sendall(b"".join(bytes(frame) for frame in frames))
    return [client.read_reply() for _ in range(count)]


def bulk(value):
    return {"bulk": list(value)}


def error(message):
    return {"error": f"ERR {message}"}


def check_rejections(client, observer, fixture):
    key = b"missing"
    assert client.request(b"ARSET", key, b"0", b"zero", b"one") == 2
    seeded = [(key, {"array": [[0, list(b"zero")], [1, list(b"one")]]})]
    invalid = error("invalid array index")
    expected = {
        "ARSET missing 0": error("wrong number of arguments for 'arset' command"),
        "ARMSET missing 0 v 1": error("wrong number of arguments for 'armset' command"),
        "ARDELRANGE missing 0 1 2": error("wrong number of arguments for 'ardelrange' command"),
        "ARLEN missing extra": error("wrong number of arguments for 'arlen' command"),
        "empty index": invalid,
        "plus sign": bulk(b"one"),
        "leading zero": bulk(b"one"),
        "negative zero": bulk(b"zero"),
        "leading whitespace": bulk(b"one"),
        "trailing whitespace": invalid,
        "overlong index": invalid,
        "NUL-suffixed index": bulk(b"one"),
        "range sentinels": invalid,
    }
    rejections = {item["label"]: item["bytes"] for item in fixture["rejections"]}
    assert rejections.keys() == expected.keys()
    for label, reply in expected.items():
        actual = send(client, [rejections[label]], 1)
        assert actual == [reply], (label, actual, reply)
        check_store(observer, seeded)

    multi, execute = fixture["multi"], fixture["exec"]
    short = "ARSET missing 0"
    assert send(client, [multi, rejections[short], execute], 3) == [
        "OK", expected[short], {"error": "EXECABORT Transaction discarded because of previous errors."},
    ]
    odd = "ARMSET missing 0 v 1"
    assert send(client, [multi, rejections[odd], execute], 3) == ["OK", "QUEUED", [expected[odd]]]
    check_store(observer, seeded)


def check_fixture(client, observer, fixture):
    steps = fixture["steps"]
    frames = [step["bytes"] for step in steps]
    replies = [step["reply"] for step in steps]
    final = steps[-1]["store"]

    assert client.request(b"FLUSHDB") == "OK"
    for position, step in enumerate(steps):
        actual = send(client, [step["bytes"]], 1)
        assert actual == [step["reply"]], (fixture["encoding"], position, actual, step)
        check_store(observer, step["store"])

    assert client.request(b"FLUSHDB") == "OK"
    assert send(client, frames, len(steps)) == replies, fixture["encoding"]
    check_store(observer, final)

    assert client.request(b"FLUSHDB") == "OK"
    assert send(client, [fixture["multi"], *frames], len(steps) + 1) == ["OK"] + ["QUEUED"] * len(steps)
    assert observer.request(b"DBSIZE") == 0
    actual = send(client, [fixture["exec"]], 1)
    assert actual == [replies], (fixture["encoding"], actual, replies)
    check_store(observer, final)

    assert client.request(b"FLUSHDB") == "OK"
    check_rejections(client, observer, fixture)
    assert client.request(b"FLUSHDB") == "OK"
    return len(steps), len(fixture["rejections"])


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    fixtures = lean_cases("WireArraysDifferential.lean")
    assert [fixture["encoding"] for fixture in fixtures] == ["multibulk", "inline"]

    with TemporaryDirectory(prefix="redis-wire-arrays-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--bitmap-default-roaring", "no", "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            socket = Path(directory) / "redis.sock"
            with connect(socket) as writer, connect(socket) as reader:
                client, observer = Client(writer), Client(reader)
                with client.input, observer.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert b"redis_version:8.12.0" in info
                    assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
                    for fixture in fixtures:
                        count, rejected = check_fixture(client, observer, fixture)
                        print(f"{fixture['encoding']}: {count} replies and full fixture stores, "
                              f"{count}-slot pipeline and clean EXEC, {rejected} rejected forms")

                    # Check the upstream success side of the cap without serializing
                    # a million repeated JSON nulls through the Lean fixture.
                    writer.settimeout(20)
                    reply = client.request(b"ARGETRANGE", b"missing", b"999999", b"0")
                    assert reply == [None] * 1_000_000
                    assert client.request(b"ARGETRANGE", b"missing", b"1000000", b"0") == error(
                        "range exceeds maximum of 1000000 items")
                    assert observer.request(b"DBSIZE") == 0
                    print("Redis 8.12.0: matched the inclusive one-million-position cap")
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
