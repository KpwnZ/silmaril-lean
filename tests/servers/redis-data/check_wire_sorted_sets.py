#!/usr/bin/env python3
"""Compare the scoped sorted-set frames and replay with pinned Redis OSS."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import tomllib

from check import C1, Client, connect, lean_cases
from check_wire_bitmaps import check_store, compare


def check_pins(reference, release_archive, source_archive):
    shard = tomllib.loads((C1 / "experimental/wire-sorted-sets.toml").read_text())
    previous = tomllib.loads((C1 / "experimental" / shard["inherits"]).read_text())
    bindings = tomllib.loads((C1 / shard["typed_family"]).read_text())
    inventory = json.loads((C1 / shard["inventory"]).read_text())
    assert shard["release"] == bindings["profile"]["release"] == inventory["release"] == reference["release"] == "8.12.0"
    assert shard["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]
    assert reference["runtime"]["platform"] == "linux/amd64"
    assert shard["status"] == "experimental" and shard["upstream_refinement"] == "unproved"

    names = {row["name"]: row for row in inventory["commands"] if row["family"] == "sorted-set"}
    typed = {row["inventory_entry"]: row for row in bindings["forms"]}
    forms = shard["forms"]
    counts = shard["counts"]
    assert forms.keys() == {"zcard", "zrem", "zrank", "zrevrank", "zrange"} <= typed.keys()
    assert set(shard["exclusions"]["other_typed_names"]) == typed.keys() - forms.keys()
    assert counts["added_typed_commands"] == counts["added_frame_encodings"] == 0
    assert counts["first_byte_routes"] == counts["added_mixed_names"] == len(forms)
    assert counts["added_argv_shapes"] == sum(len(form["shapes"]) for form in forms.values())
    for name in ("mixed_unbatched_names", "mixed_clean_exec_names_with_controls"):
        assert counts[name] == previous["counts"][name] + len(forms)
    for name, form in forms.items():
        row = names[name]
        assert row["source"] in typed[name]["redis_source"]
        assert bindings["profile"]["inventory_profile"] in row["profiles"]
        assert (form["handler"], form["registry_arity"]) == (row["handler"], row["arity"])

    if release_archive is not None:
        with release_archive.open("rb") as archive:
            assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
        paths = {"src/object.c", "src/util.c"}
        paths.update(path for name in forms for path in typed[name]["redis_source"])
        with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
            prefix = f"redis-{shard['server_commit']}/"
            for path in sorted(paths):
                assert release.extractfile(f"redis-{shard['release']}/{path}").read() == (
                    source.extractfile(prefix + path).read()
                ), path
            for name, form in forms.items():
                command = json.load(source.extractfile(prefix + names[name]["source"]))[name.upper()]
                assert (command["function"], command["arity"]) == (form["handler"], form["registry_arity"])
        print(f"Full release SHA-256 and {len(paths)} cited files match the pinned source")
    print("Release, commit, runtime and five registry bindings agree")
    return shard["empirical"]


def seed(client, rows, encoding):
    assert client.request(b"FLUSHDB") == "OK"
    for key, value in rows:
        if value is None:
            continue
        key = bytes(key)
        if "sortedSet" in value:
            args = []
            for member, score in value["sortedSet"]:
                decoded, = struct.unpack(">d", struct.pack(">Q", score["binary64"]))
                args.extend([repr(decoded).encode("ascii"), bytes(member["bulk"])])
            assert client.request(b"ZADD", key, *args) == len(args) // 2
            assert client.request(b"OBJECT", b"ENCODING", key) == {"bulk": list(encoding)}
        elif "string" in value:
            assert client.request(b"SET", key, bytes(value["string"])) == "OK"
        elif "set" in value:
            assert client.request(b"SADD", key, *(bytes(member) for member in value["set"])) == len(value["set"])
        else:
            raise AssertionError(value)
    check_store(client, rows)


def match_outcome(actual, outcomes):
    matches = [row["store"] for row in outcomes if row["replies"] == actual]
    assert len(matches) == 1, (actual, [row["replies"] for row in outcomes])
    return matches[0]


def probe(path, reference, checked, encoding, bulk_limit):
    with connect(path) as writer, connect(path) as reader:
        client, observer = Client(writer), Client(reader)
        with client.input, observer.input:
            info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
            assert f"redis_version:{reference['release']}".encode() in info
            assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
            for name, value in [(b"bitmap-default-roaring", b"no"),
                                (b"proto-max-bulk-len", str(bulk_limit).encode())]:
                assert client.request(b"CONFIG", b"GET", name) == [{"bulk": list(name)}, {"bulk": list(value)}]

            seed(client, checked["initial"], encoding)
            client.connection.sendall(bytes(checked["plain"]))
            actual = [client.read_reply() for _ in checked["outcomes"][0]["replies"]]
            check_store(client, match_outcome(actual, checked["outcomes"]))

            seed(client, checked["initial"], encoding)
            compare(client, checked["queue"])
            compare(observer, checked["before"])
            check_store(observer, checked["initial"])
            client.connection.sendall(bytes(checked["exec"]))
            final = match_outcome(client.read_reply(), checked["outcomes"])
            compare(observer, checked["after"])
            check_store(observer, final)

            seed(client, checked["initial"], encoding)
            for case in checked["boundary"] + [checked["rejected_exec"]]:
                compare(client, case)
                check_store(client, checked["initial"])


def check_counts(checked, evidence):
    outcomes = checked["outcomes"]
    assert len(outcomes) == evidence["sample_pairs"] == 2
    for outcome in outcomes:
        assert len(outcome["replies"]) == evidence["unbatched_frame_replies"] == evidence["exec_fifo_replies"]
        for store in (outcome["store"], checked["initial"]):
            assert len(store) == len({bytes(key) for key, _ in store}) == evidence["store_rows"]
        assert sum(value is not None for _, value in outcome["store"]) == evidence["final_present_keys"]
    assert len(checked["queue"]["replies"]) + 1 == evidence["exec_frame_replies"]
    assert len(checked["before"]["replies"]) + len(checked["after"]["replies"]) == evidence["observer_reads"]
    assert len(checked["boundary"]) == evidence["boundary_pipelines"]
    assert checked["rejected_exec"] and evidence["excluded_transactions"] == 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path)
    parser.add_argument("--source-archive", type=Path)
    args = parser.parse_args()
    if (args.release_archive is None) != (args.source_archive is None):
        parser.error("provide both the full release archive and the pinned commit archive")

    reference = json.loads((C1 / "reference.json").read_text())
    evidence = check_pins(reference, args.release_archive, args.source_archive)
    checked, = lean_cases("WireSortedSetsDifferential.lean")
    check_counts(checked, evidence)

    runtime = reference["runtime"]
    bulk_limit = evidence["proto_max_bulk_len"]
    for encoding, limit in evidence["encodings"].items():
        with TemporaryDirectory(prefix="redis-wire-sorted-sets-") as directory:
            container = subprocess.check_output([
                "docker", "run", "--rm", "-d", "--network", "host",
                "--platform", runtime["platform"], "--entrypoint", "redis-server",
                "--user", f"{os.getuid()}:{os.getgid()}",
                "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
                "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                "--save", "", "--appendonly", "no", "--bitmap-default-roaring", "no",
                "--proto-max-bulk-len", str(bulk_limit), "--zset-max-listpack-entries", str(limit),
            ], text=True).strip()
            try:
                probe(Path(directory) / "redis.sock", reference, checked, encoding.encode("ascii"), bulk_limit)
            finally:
                subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
        print(f"Redis {reference['release']} {encoding}: {evidence['unbatched_frame_replies']} unbatched, "
              f"{evidence['exec_frame_replies']} transaction frame replies ({evidence['exec_fifo_replies']} EXEC slots), "
              f"two complete final stores, two observer reads, {evidence['boundary_pipelines']} boundary pipelines "
              "and one excluded clean-EXEC form matched")


if __name__ == "__main__":
    main()
