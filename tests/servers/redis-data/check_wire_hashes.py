#!/usr/bin/env python3
"""Compare the cumulative hash routes with pinned Redis OSS in RESP2."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_hash import matches_spec
from check_wire_arrays import bulk, error, send
from check_wire_bitmaps import check_store


HASH = b"\x00\xff"
WRONG = b"wrong"
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
SIGNED_MAGNITUDE = error("value is out of range, value must between -9223372036854775807 and 9223372036854775807")


def check_rejections(client, observer, fixture):
    assert client.request(b"FLUSHDB") == "OK"
    assert client.request(b"SET", WRONG, b"string") == "OK"
    count_error = error("invalid number of fields")
    expected = {
        "short HINCRBY": error("wrong number of arguments for 'hincrby' command"),
        "long HINCRBY": error("wrong number of arguments for 'hincrby' command"),
        "short HGETEX": error("wrong number of arguments for 'hgetex' command"),
        "short HRANDFIELD": error("wrong number of arguments for 'hrandfield' command"),
        "absent zero field count": count_error,
        "wrong type before field count": WRONG_TYPE,
        "negative field count": count_error,
        "leading plus field count": count_error,
        "leading zero field count": count_error,
        "NUL in field count": count_error,
        "largest field count": error("wrong number of arguments"),
        "field count overflow": count_error,
        "short field block": error("wrong number of arguments"),
        "long field block": error("unknown argument: b"),
        "duplicate field block": error("FIELDS keyword specified multiple times"),
        "PERSIST prefix": [bulk(b"value")],
        "PERSIST suffix": [bulk(b"value")],
        "past deadline": [bulk(b"value")],
        "wrong sample flag": error("syntax error"),
        "invalid count before flag": error("value is not an integer or out of range"),
        "minimum count before flag": SIGNED_MAGNITUDE,
        "extra sample flag": error("syntax error"),
    }
    frames = {item["label"]: item["bytes"] for item in fixture["rejections"]}
    assert frames.keys() == expected.keys()
    for label, reply in expected.items():
        client.request(b"HSET", HASH, b"a", b"value")
        actual = send(client, [frames[label]], 1)
        assert actual == [reply], (label, actual, reply)
        hash_value = None if label == "past deadline" else {"hash": [[list(b"a"), list(b"value")]]}
        check_store(observer, [(WRONG, {"string": list(b"string")}), (HASH, hash_value), (b"missing", None)])

    dirty = "short HGETEX"
    multi, execute = fixture["multi"], fixture["exec"]
    assert send(client, [multi, frames[dirty], execute], 3) == [
        "OK", expected[dirty], {"error": "EXECABORT Transaction discarded because of previous errors."},
    ]
    for slot in ["wrong type before field count", "wrong sample flag", "invalid count before flag"]:
        assert send(client, [multi, frames[slot], execute], 3) == ["OK", "QUEUED", [expected[slot]]]
    return len(frames)


def check_fixture(client, observer, fixture, hash_encoding):
    steps = fixture["steps"]
    frames = [step["bytes"] for step in steps]
    final = steps[-1]["store"]

    assert client.request(b"FLUSHDB") == "OK"
    for position, step in enumerate(steps):
        actual, = send(client, [step["bytes"]], 1)
        assert matches_spec(actual, step["reply"]), (fixture["encoding"], position, actual, step)
        check_store(observer, step["store"])
    assert observer.request(b"OBJECT", b"ENCODING", HASH) == bulk(hash_encoding)

    def check_replies(replies):
        for position, (actual, step) in enumerate(zip(replies, steps, strict=True)):
            assert matches_spec(actual, step["reply"]), (fixture["encoding"], position, actual, step)

    assert client.request(b"FLUSHDB") == "OK"
    check_replies(send(client, frames, len(steps)))
    check_store(observer, final)

    assert client.request(b"FLUSHDB") == "OK"
    assert send(client, [fixture["multi"], *frames], len(steps) + 1) == ["OK"] + ["QUEUED"] * len(steps)
    assert observer.request(b"DBSIZE") == 0
    replies, = send(client, [fixture["exec"]], 1)
    assert isinstance(replies, list), replies
    check_replies(replies)
    check_store(observer, final)

    rejected = check_rejections(client, observer, fixture)
    print(f"{fixture['encoding']}/{hash_encoding.decode()}: {len(steps)} sequential replies and full stores, "
          f"{len(steps)} pipeline replies and clean EXEC slots, {rejected} exclusions and 4 queue probes")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    fixtures = lean_cases("WireHashesDifferential.lean")
    assert [fixture["encoding"] for fixture in fixtures] == ["multibulk", "inline"]

    with TemporaryDirectory(prefix="redis-wire-hashes-") as directory:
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
                    for entries, encoding in [(b"512", b"listpack"), (b"0", b"hashtable")]:
                        assert client.request(b"CONFIG", b"SET", b"hash-max-listpack-entries", entries) == "OK"
                        for fixture in fixtures:
                            check_fixture(client, observer, fixture, encoding)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
