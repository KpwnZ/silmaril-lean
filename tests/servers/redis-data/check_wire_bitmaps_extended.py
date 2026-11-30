#!/usr/bin/env python3
"""Check the dense BITPOS and BITOP framed profile against the pinned Redis runtime."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import tomllib

from check import C1, Client, connect, lean_cases
from check_wire_bitmaps import check_store, compare


def check_pins(reference, release_archive, source_archive):
    shard = tomllib.loads((C1 / "experimental/wire-bitmaps-extended.toml").read_text())
    previous = tomllib.loads((C1 / "experimental" / shard["inherits"]).read_text())
    bindings = tomllib.loads((C1 / "data-bindings-bitmaps.toml").read_text())
    inventory = json.loads((C1 / "inventory.json").read_text())
    profile = bindings["profile"]
    assert shard["release"] == profile["release"] == inventory["release"] == reference["release"] == "8.12.0"
    assert shard["server_commit"] == profile["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]
    assert reference["runtime"]["platform"] == "linux/amd64"
    assert shard["model"]["bitmap_default_roaring"] is profile["bitmap_default_roaring"] is False

    bitmap = {row["name"]: row for row in inventory["commands"] if row["family"] == "bitmap"}
    typed = {form["inventory_entry"]: form for form in bindings["forms"]}
    forms = shard["forms"]
    assert forms.keys() == typed.keys() - previous["forms"].keys() == {"bitpos", "bitop"}
    assert set(shard["exclusions"]["commands"]) == bitmap.keys() - typed.keys()
    counts = shard["counts"]
    assert counts["first_byte_routes"] == counts["added_mixed_names"] == len(forms)
    assert counts["added_argv_shapes"] == len(forms["bitpos"]["shapes"]) + len(forms["bitop"]["source_counts"])
    assert counts["added_typed_commands"] == counts["added_frame_encodings"] == 0
    for name in ("mixed_unbatched_names", "mixed_clean_exec_names_with_controls"):
        assert counts[name] == previous["counts"][name] + len(forms)
    for name, form in forms.items():
        row = bitmap[name]
        assert form["argv"] == typed[name]["form"]
        assert row["source"] in typed[name]["redis_source"]
        assert profile["inventory_profile"] in row["profiles"]
        assert (form["handler"], form["registry_arity"]) == (row["handler"], row["arity"])

    if release_archive is not None:
        with release_archive.open("rb") as archive:
            assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
        paths = set(profile["supporting_source"])
        paths.update(path for name in forms for path in typed[name]["redis_source"])
        with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
            for path in sorted(paths):
                released = release.extractfile(f"redis-{shard['release']}/{path}").read()
                pinned = source.extractfile(f"redis-{shard['server_commit']}/{path}").read()
                assert released == pinned, path
            for name, form in forms.items():
                path = bitmap[name]["source"]
                row = json.load(source.extractfile(f"redis-{shard['server_commit']}/{path}"))[name.upper()]
                assert (row["function"], row["arity"]) == (form["handler"], form["registry_arity"])
                if name == "bitpos":
                    bounds = row["arguments"][2]
                    assert bounds["optional"]
                    first, end = bounds["arguments"]
                    assert first["name"] == "start" and end["optional"]
                    last, unit = end["arguments"]
                    assert last["name"] == "end" and unit["optional"]
                    assert [item["token"] for item in unit["arguments"]] == form["units"]
                else:
                    assert set(form["source_counts"]) == {item["token"] for item in row["arguments"][0]["arguments"]}
        print(f"Full release SHA-256 and {len(paths)} cited files match the pinned source")
    print("Release, commit, runtime and both registry bindings agree")
    return shard["empirical"]


def probe(path, reference, checked, bulk_limit):
    with connect(path) as writer, connect(path) as reader:
        client, observer = Client(writer), Client(reader)
        with client.input, observer.input:
            info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
            assert f"redis_version:{reference['release']}".encode() in info
            assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
            for name, value in [
                (b"bitmap-default-roaring", b"no"),
                (b"proto-max-bulk-len", str(bulk_limit).encode()),
            ]:
                assert client.request(b"CONFIG", b"GET", name) == [{"bulk": list(name)}, {"bulk": list(value)}]

            empty = [(key, None) for key, _ in checked["store"]]
            check_store(client, empty)
            compare(client, checked["plain"])
            check_store(client, checked["store"])
            assert client.request(b"FLUSHDB") == "OK"

            compare(client, checked["queue"])
            compare(observer, checked["before"])
            check_store(observer, empty)
            compare(client, checked["exec"])
            compare(observer, checked["after"])
            check_store(observer, checked["store"])
            assert client.request(b"FLUSHDB") == "OK"

            assert client.request(b"SET", b"k", b"\x80\x01") == "OK"
            boundary_store = [(list(b"k"), {"string": [0x80, 1]}), (list(b"out"), None)]
            for case in checked["boundary"] + [checked["rejected_exec"]]:
                compare(client, case)
                check_store(client, boundary_store)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path)
    parser.add_argument("--source-archive", type=Path)
    args = parser.parse_args()
    if (args.release_archive is None) != (args.source_archive is None):
        parser.error("provide both the full release archive and the pinned commit archive")

    reference = json.loads((C1 / "reference.json").read_text())
    checked_evidence = check_pins(reference, args.release_archive, args.source_archive)
    checked, = lean_cases("WireBitmapsExtendedDifferential.lean")
    plain_count = len(checked["plain"]["replies"])
    exec_count = len(checked["queue"]["replies"]) + len(checked["exec"]["replies"])
    fifo_count = len(checked["exec"]["replies"][0])
    boundary_count = len(checked["boundary"])
    assert plain_count == checked_evidence["unbatched_frame_replies"]
    assert exec_count == checked_evidence["exec_frame_replies"]
    assert fifo_count == checked_evidence["exec_fifo_replies"]
    assert boundary_count == checked_evidence["boundary_pipelines"]
    assert sum(row[1] is not None for row in checked["store"]) == checked_evidence["final_present_keys"]
    assert len(checked["store"]) == checked_evidence["final_store_rows"]
    assert len({bytes(row[0]) for row in checked["store"]}) == len(checked["store"])

    runtime = reference["runtime"]
    bulk_limit = checked_evidence["proto_max_bulk_len"]
    with TemporaryDirectory(prefix="redis-wire-bitmaps-extended-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no", "--bitmap-default-roaring", "no",
            "--proto-max-bulk-len", str(bulk_limit),
        ], text=True).strip()
        try:
            probe(Path(directory) / "redis.sock", reference, checked, bulk_limit)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(f"Redis {reference['release']}: {plain_count} unbatched and {exec_count} transaction frame replies "
          f"({fifo_count} FIFO replies), two whole final stores, two observer reads, "
          f"{boundary_count} boundary pipelines and one excluded clean-EXEC form matched")


if __name__ == "__main__":
    main()
