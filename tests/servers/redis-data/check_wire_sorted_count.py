#!/usr/bin/env python3
"""Compare exact ZCOUNT admission with pinned Redis and probe excluded upstream forms."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_wire_bitmaps import check_store
from check_wire_sorted_scores import check_mixed, compare, exec_frames, seed, send


def check_source(reference, release_archive, source_archive):
    with release_archive.open("rb") as archive:
        assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
    inventory = json.loads((C1 / "inventory.json").read_text())
    commit, image = reference["server"]["commit"], reference["runtime"]["image"]
    assert (inventory["release"], inventory["server_commit"], inventory["runtime_image"]) == (
        "8.12.0", commit, image)
    row, = [row for row in inventory["commands"] if row["name"] == "zcount"]
    assert "standalone-core" in row["profiles"]
    paths = ("src/t_zset.c", "src/zset_btree.c", "src/fast_float_strtod.c",
             "src/object.c", "src/util.c", "src/networking.c", "src/sds.c",
             "src/server.c", "src/multi.c", "src/db.c")
    with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
        def read(path):
            pinned = source.extractfile(f"redis-{commit}/{path}").read()
            assert pinned == release.extractfile(f"redis-8.12.0/{path}").read(), path
            return pinned

        for path in paths:
            read(path)
        command = json.loads(read(row["source"]))["ZCOUNT"]
        assert (command["function"], command["arity"]) == (row["handler"], row["arity"]) == ("zcountCommand", 4)
    print(f"Redis 8.12.0 release SHA-256, {len(paths)} cited C files and ZCOUNT registration match {commit}", flush=True)


def check_admitted(client, observer, fixture, encoding):
    frames, expected, store = (fixture[field] for field in ("frames", "replies", "store"))
    seed(client, store, encoding, negative_zero=True)
    for index, (frame, want) in enumerate(zip(frames, expected, strict=True)):
        compare(send(client, [frame], 1), [want], (encoding, fixture["encoding"], index))
        check_store(observer, store)
    compare(send(client, frames, len(frames)), expected, "ZCOUNT pipeline")
    check_store(observer, store)
    compare(exec_frames(client, observer, fixture, store), expected, "ZCOUNT clean EXEC")
    check_store(observer, store)
    print(f"{encoding.decode()} / {fixture['encoding']}: {len(frames)} admitted sequential, pipeline and clean EXEC "
          "replies with full stores", flush=True)


def check_upstream_exclusions(client, observer, fixture, encoding):
    """Observe Redis's larger command domain independently of the model's argv errors."""
    invalid = {"error": "ERR min or max is not a float"}
    arity = {"error": "ERR wrong number of arguments for 'zcount' command"}
    expected = {
        "keyless": arity, "short": arity, "extra": arity,
        "empty": 2, "bare-open": 0, "double-open": invalid,
        "neg-zero": 2, "open-neg-zero": 0, "plus-zero": 2, "leading-zero": 2,
        "decimal": 2, "exponent": 2, "hex": 2, "leading-space": 2, "trailing-space": invalid,
        "nul-suffix": 2, "nul-prefix": 2, "nonascii": invalid,
        "underflow": 2, "overflow": 1, "bare-inf": 1, "caps-inf": 1, "long-inf": 1,
        "wide-exact": 2, "positive-round": 1, "negative-round": 1,
        "nan": invalid, "nan-payload": invalid, "wrongtype-malformed": invalid,
        "missing-malformed": invalid, "both-malformed": invalid,
    }
    rejected = fixture["rejected"]
    assert rejected.keys() == expected.keys()
    following, first = fixture["frames"][0], fixture["replies"][0]
    for label, want in expected.items():
        compare(send(client, [rejected[label], following], 2), [want, first], label)
        check_store(observer, fixture["store"])

    # Correct arity queues even malformed bounds. The range error appears in
    # its EXEC slot before any WRONGTYPE or missing-key observation.
    malformed = [rejected[label] for label in ("wrongtype-malformed", "missing-malformed")]
    queued = {**fixture, "frames": [following, *malformed, following]}
    compare(exec_frames(client, observer, queued, fixture["store"]),
            [first, invalid, invalid, first], "upstream handler error slots")

    # A registry arity failure occurs before queuing and dirties Redis's MULTI.
    compare(send(client, [fixture["multi"], following, rejected["short"], fixture["exec"], following], 5),
            ["OK", "QUEUED", arity, {"error": "EXECABORT Transaction discarded because of previous errors."}, first],
            "upstream dirty EXEC")
    check_store(observer, fixture["store"])
    print(f"{encoding.decode()} / {fixture['encoding']}: {len(rejected)} upstream-only boundary pipelines, "
          "two malformed handler slots and one dirty arity transaction", flush=True)


def probe(runtime, fixture, encoding, listpack_limit):
    with TemporaryDirectory(prefix="redis-wire-sorted-count-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no", "--proto-max-bulk-len", "1048576",
            "--hll-sparse-max-bytes", "3000", "--bitmap-default-roaring", "no",
            "--zset-max-listpack-entries", str(listpack_limit),
        ], text=True).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as writer, connect(path) as reader:
                client, observer = Client(writer), Client(reader)
                with client.input, observer.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                    for name, value in ((b"proto-max-bulk-len", b"1048576"),
                                        (b"zset-max-listpack-entries", str(listpack_limit).encode())):
                        assert client.request(b"CONFIG", b"GET", name) == [
                            {"bulk": list(name)}, {"bulk": list(value)}]
                    check_mixed(client, observer, fixture["mixed"], encoding)
                    for boundary in fixture["boundaries"]:
                        check_admitted(client, observer, boundary, encoding)
                        check_upstream_exclusions(client, observer, boundary, encoding)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path, required=True)
    parser.add_argument("--source-archive", type=Path, required=True)
    args = parser.parse_args()
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0" and reference["runtime"]["platform"] == "linux/amd64"
    check_source(reference, args.release_archive, args.source_archive)
    fixture, = lean_cases("WireSortedCountDifferential.lean")
    for encoding, limit in ((b"listpack", 128), (b"btree", 0)):
        probe(reference["runtime"], fixture, encoding, limit)


if __name__ == "__main__":
    main()
