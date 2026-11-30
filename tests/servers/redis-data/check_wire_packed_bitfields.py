#!/usr/bin/env python3
"""Compare packed bitfield frames and clean EXEC with pinned Redis OSS 8.12.0."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_wire_arrays import error, send
from check_wire_bitmaps import check_store


BULK_LIMIT = 1048576
DIRTY = {"error": "EXECABORT Transaction discarded because of previous errors."}


def check_exclusions(client, observer, fixture):
    assert client.request(b"FLUSHDB") == "OK"
    empty = [(key, None) for key in fixture["keys"]]
    frames = {item["label"]: item["bytes"] for item in fixture["rejections"]}
    multi, execute = fixture["multi"], fixture["exec"]
    for command in ("BITFIELD", "BITFIELD_RO"):
        short = frames[f"short {command}"]
        extra = frames[f"{command} token cap"]
        arity = error(f"wrong number of arguments for '{command.lower()}' command")
        assert send(client, [short], 1) == [arity]
        assert send(client, [extra], 1) == [[0]]
        check_store(observer, empty)
        assert send(client, [multi, short, extra, execute], 4) == ["OK", arity, "QUEUED", DIRTY]
        assert send(client, [multi, extra, execute], 3) == ["OK", "QUEUED", [[0]]]
        check_store(observer, empty)
    return len(frames)


def check_fixture(client, observer, fixture):
    steps = fixture["steps"]
    frames = [step["bytes"] for step in steps]
    expected = [step["reply"] for step in steps]
    final_store = steps[-1]["store"]

    def compare(actual, want, context):
        for i, (reply, expected_reply) in enumerate(zip(actual, want, strict=True)):
            assert reply == expected_reply, (fixture["encoding"], context, i, reply, expected_reply)

    assert client.request(b"FLUSHDB") == "OK"
    for i, step in enumerate(steps):
        actual, = send(client, [step["bytes"]], 1)
        assert actual == step["reply"], (fixture["encoding"], "sequential", i, actual, step)
        check_store(observer, step["store"])

    assert client.request(b"FLUSHDB") == "OK"
    compare(send(client, frames, len(frames)), expected, "pipeline")
    check_store(observer, final_store)

    assert client.request(b"FLUSHDB") == "OK"
    assert send(client, [fixture["multi"], *frames], len(frames) + 1) == ["OK"] + ["QUEUED"] * len(frames)
    check_store(observer, [(key, None) for key in fixture["keys"]])
    replies, = send(client, [fixture["exec"]], 1)
    assert isinstance(replies, list), replies
    compare(replies, expected, "EXEC")
    check_store(observer, final_store)

    excluded = check_exclusions(client, observer, fixture)
    print(f"{fixture['encoding']}: {len(steps)} sequential replies and full stores, "
          f"{len(steps)} pipeline replies and final store, {len(steps)} clean EXEC slots and full final store, "
          f"{excluded} argv exclusions and 4 queue/arity probes")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    fixtures = lean_cases("WirePackedBitfieldsDifferential.lean")
    assert [fixture["encoding"] for fixture in fixtures] == ["multibulk", "inline"]

    with TemporaryDirectory(prefix="redis-wire-packed-bitfields-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--bitmap-default-roaring", "no", "--proto-max-bulk-len", str(BULK_LIMIT),
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            socket = Path(directory) / "redis.sock"
            with connect(socket) as writer, connect(socket) as reader:
                client, observer = Client(writer), Client(reader)
                with client.input, observer.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert b"redis_version:8.12.0" in info
                    assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
                    for key, value in [(b"bitmap-default-roaring", b"no"),
                                       (b"proto-max-bulk-len", str(BULK_LIMIT).encode())]:
                        assert client.request(b"CONFIG", b"GET", key) == [
                            {"bulk": list(key)}, {"bulk": list(value)}]
                    registry = client.request(b"COMMAND", b"INFO", b"BITFIELD", b"BITFIELD_RO")
                    assert [entry[:2] for entry in registry] == [
                        [{"bulk": list(b"bitfield")}, -2], [{"bulk": list(b"bitfield_ro")}, -2]]
                    for fixture in fixtures:
                        check_fixture(client, observer, fixture)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
