#!/usr/bin/env python3
"""Compare framed PFADD and clean EXEC with pinned Redis OSS 8.12.0."""

from itertools import groupby
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_wire_arrays import error, send
from check_wire_bitmaps import check_store


BULK_LIMIT = 1048576
THRESHOLDS = [0, 20, 21, 3000, 9223372036854775807]


def check_fixture(client, observer, fixture):
    steps = fixture["steps"]
    frames = [step["bytes"] for step in steps]
    expected = [step["reply"] for step in steps]
    final_store = steps[-1]["store"]
    encoding = fixture["encoding"]

    def compare(actual, want, context):
        for i, (reply, expected_reply) in enumerate(zip(actual, want, strict=True)):
            assert reply == expected_reply, (encoding, context, i, reply, expected_reply)

    assert client.request(b"FLUSHDB") == "OK"
    for i, step in enumerate(steps):
        compare(send(client, [step["bytes"]], 1), [step["reply"]], f"sequential step {i}")
        check_store(observer, step["store"])

    assert client.request(b"FLUSHDB") == "OK"
    compare(send(client, frames, len(frames)), expected, "pipeline")
    check_store(observer, final_store)

    assert client.request(b"FLUSHDB") == "OK"
    assert send(client, [fixture["multi"], *frames], len(frames) + 1) == ["OK"] + ["QUEUED"] * len(frames)
    assert observer.request(b"DBSIZE") == 0
    replies, = send(client, [fixture["exec"]], 1)
    compare(replies, expected, "EXEC")
    check_store(observer, final_store)

    assert client.request(b"FLUSHDB") == "OK"
    arity = error("wrong number of arguments for 'pfadd' command")
    assert send(client, [fixture["keyless"], frames[0]], 2) == [arity, None]
    assert send(client, [fixture["multi"], fixture["keyless"], fixture["discard"]], 3) == ["OK", arity, "OK"]
    unknown, following = send(client, [fixture["suffixed"], frames[0]], 2)
    assert unknown["error"].startswith("ERR unknown command ") and following is None
    assert observer.request(b"DBSIZE") == 0

    if encoding == "inline":
        assert send(client, [fixture["inlineCap"], frames[0]], 2) == [1, None]
        check_store(observer, [(b"cap", {"string": list(b"HYLL\x01" + bytes(10) + b"\x80\x7f\xff")})])

    print(f"{encoding}, sparse limit {fixture['sparseMaxBytes']}: "
          f"{len(steps)} sequential replies and full stores, {len(steps)} pipeline replies and full store, "
          f"{len(steps)} clean EXEC slots and full store, keyless and whole-token boundaries", flush=True)


def check_threshold(runtime, limit, fixtures):
    with TemporaryDirectory(prefix="redis-wire-hyperloglog-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--bitmap-default-roaring", "no", "--proto-max-bulk-len", str(BULK_LIMIT),
            "--hll-sparse-max-bytes", str(limit), "--save", "", "--appendonly", "no",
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
                                       (b"proto-max-bulk-len", str(BULK_LIMIT).encode()),
                                       (b"hll-sparse-max-bytes", str(limit).encode())]:
                        assert client.request(b"CONFIG", b"GET", key) == [
                            {"bulk": list(key)}, {"bulk": list(value)}]
                    registry, = client.request(b"COMMAND", b"INFO", b"PFADD")
                    assert registry[:2] == [{"bulk": list(b"pfadd")}, -2]
                    for fixture in fixtures:
                        check_fixture(client, observer, fixture)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    fixtures = lean_cases("WireHyperLogLogDifferential.lean")
    assert [(f["sparseMaxBytes"], f["encoding"]) for f in fixtures] == [
        (limit, encoding) for limit in THRESHOLDS for encoding in ("multibulk", "inline")]
    for limit, group in groupby(fixtures, key=lambda fixture: fixture["sparseMaxBytes"]):
        check_threshold(reference["runtime"], limit, group)


if __name__ == "__main__":
    main()
