#!/usr/bin/env python3
"""Compare restricted ZADD and its upstream boundaries against pinned Redis OSS."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_wire_bitmaps import check_store
from check_wire_sorted_scores import check_mixed, compare, exec_frames, seed, send


def check_source(reference, release_archive, source_archive):
    release_id = reference["release"]
    commit = reference["server"]["commit"]
    with release_archive.open("rb") as archive:
        assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
    inventory = json.loads((C1 / "inventory.json").read_text())
    assert (inventory["release"], inventory["server_commit"], inventory["runtime_image"]) == (
        release_id, commit, reference["runtime"]["image"])
    row, = [row for row in inventory["commands"] if row["name"] == "zadd"]
    assert "standalone-core" in row["profiles"]
    paths = ("src/t_zset.c", "src/zset_btree.c", "src/listpack.c", "src/fast_float_strtod.c",
             "src/object.c", "src/util.c", "src/networking.c", "src/sds.c",
             "src/server.c", "src/multi.c", "src/db.c")
    with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
        def read(path):
            pinned = source.extractfile(f"redis-{commit}/{path}").read()
            assert pinned == release.extractfile(f"redis-{release_id}/{path}").read(), path
            return pinned

        for path in paths:
            read(path)
        command = json.loads(read(row["source"]))["ZADD"]
        assert (command["function"], command["arity"]) == (row["handler"], row["arity"]) == ("zaddCommand", -4)
    print(f"Redis {release_id} release SHA-256, {len(paths)} C files and ZADD registration match {commit}", flush=True)


def check_admitted(client, observer, fixture, encoding):
    frames, expected, stores = (fixture[field] for field in ("frames", "replies", "stores"))
    initial, *after = stores
    seed(client, initial, encoding, negative_zero=True)
    key = bytes(initial[0][0])
    raw_zero = b"0" if encoding == b"listpack" else b"-0"
    assert observer.request(b"ZSCORE", key, b"negZero") == {"bulk": list(raw_zero)}
    for index, (frame, want, store) in enumerate(zip(frames, expected, after, strict=True)):
        compare(send(client, [frame], 1), [want], (encoding, fixture["encoding"], index))
        check_store(observer, store)
        for name, value in store:
            if value and "sortedSet" in value:
                assert observer.request(b"OBJECT", b"ENCODING", bytes(name)) == {"bulk": list(encoding)}
    assert observer.request(b"ZSCORE", key, b"negZero") == {"bulk": list(raw_zero)}

    for mode in ("pipeline", "EXEC"):
        seed(client, initial, encoding, negative_zero=True)
        replies = (send(client, frames, len(frames)) if mode == "pipeline"
                   else exec_frames(client, observer, fixture, initial))
        compare(replies, expected, (encoding, fixture["encoding"], mode))
        check_store(observer, stores[-1])
    print(f"{encoding.decode()} / {fixture['encoding']}: {len(frames)} admitted sequential, pipeline and clean EXEC "
          "replies with full stores", flush=True)


def bits(value):
    packed = struct.pack(">d", value)
    return struct.unpack(">Q", packed)[0]


def check_upstream_exclusions(client, observer, fixture, encoding):
    def err(message):
        return {"error": f"ERR {message}"}

    arity = err("wrong number of arguments for 'zadd' command")
    invalid = err("value is not a valid float")
    syntax = err("syntax error")
    nx_conflict = err("XX and NX options at the same time are not compatible")
    gt_conflict = err("GT, LT, and/or NX options at the same time are not compatible")
    missing, outside, member = b"missing", b"outside", b"m"
    accepted = {
        "c-string-option": 0, "neg-zero": 0, "plus-zero": 0, "leading-zero": 0, "decimal": 0.5,
        "exponent": 100, "hex": 4, "neg-inf": -float("inf"), "pos-inf": float("inf"),
        "wide-exact": 9007199254740994, "positive-round": 9007199254740992, "negative-round": -9007199254740992,
    }
    expected = {
        "keyless": arity, "short": arity, "options-only": syntax, "odd-conflict": syntax,
        "incr": {"binary64": bits(1)}, "incr-xx": None,
        "incr-arity": err("INCR option supports a single increment-element pair"),
        "incr-round": {"binary64": bits(9007199254740992)},
        "incr-nan": err("resulting score is not a number (NaN)"),
        "conflict-invalid": nx_conflict, "gt-conflict-incr": gt_conflict,
        **dict.fromkeys(accepted, 1),
        **dict.fromkeys(("unknown", "empty", "open", "leading-space", "trailing-space", "nul-suffix", "nonascii",
                         "underflow", "overflow", "nan", "nan-payload", "late-existing", "late-after-writer", "late-missing",
                         "late-wrong"), invalid),
    }
    rejected = fixture["rejected"]
    assert rejected.keys() == expected.keys()
    initial = fixture["stores"][0]
    following, first = fixture["frames"][0], fixture["replies"][0]
    seed(client, initial, encoding, negative_zero=True)
    observed = {**accepted, "incr": 1, "incr-round": 9007199254740992, "incr-nan": float("inf")}
    for label, want in expected.items():
        # The existing score makes a canonical increment round, or turns
        # opposite infinities into an upstream handler error.
        if label == "incr-round":
            assert client.request(b"ZADD", outside, b"9007199254740992", member) == 1
        if label == "incr-nan":
            assert client.request(b"ZADD", outside, b"+inf", member) == 1
        compare(send(client, [rejected[label], following], 2), [want, first], label)
        if label in observed:
            observer.check_value(outside, {"sortedSet": [[{"bulk": list(member)},
                                                            {"binary64": bits(observed[label])}]]})
            assert client.request(b"DEL", outside) == 1
        check_store(observer, initial)

    # Handler errors appear in their own slots, even after a successful writer.
    # The invalid later pair must leave the earlier successful score intact.
    writer = fixture["frames"][1]
    handler_labels = ("odd-conflict", "conflict-invalid", "gt-conflict-incr", "incr-arity",
                      "late-existing", "late-after-writer", "late-missing", "late-wrong")
    queued = {**fixture, "frames": [writer, *(rejected[label] for label in handler_labels), following]}
    compare(exec_frames(client, observer, queued, initial),
            [fixture["replies"][1], *(expected[label] for label in handler_labels), first], "handler EXEC errors")
    assert observer.request(b"ZCARD", missing) == 2
    check_store(observer, fixture["stores"][2])

    # A registry arity error dirties MULTI and discards a previously queued writer.
    seed(client, initial, encoding, negative_zero=True)
    compare(send(client, [fixture["multi"], writer, rejected["short"], fixture["exec"], following], 5),
            ["OK", "QUEUED", arity, {"error": "EXECABORT Transaction discarded because of previous errors."}, first],
            "upstream dirty EXEC")
    check_store(observer, initial)
    print(f"{encoding.decode()} / {fixture['encoding']}: {len(rejected)} upstream-only pipelines, "
          f"{len(handler_labels)} handler error slots and one dirty arity transaction", flush=True)


def probe(runtime, fixture, encoding, listpack_limit):
    with TemporaryDirectory(prefix="redis-wire-sorted-add-") as directory:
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
    fixture, = lean_cases("WireSortedAddDifferential.lean")
    for encoding, limit in ((b"listpack", 128), (b"btree", 0)):
        probe(reference["runtime"], fixture, encoding, limit)


if __name__ == "__main__":
    main()
