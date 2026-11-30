#!/usr/bin/env python3
"""Compare scoped dense bitmap frames with the pinned Redis OSS runtime."""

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


def check_pins(reference, release_archive, source_archive):
    shard = tomllib.loads((C1 / "experimental/wire-bitmaps.toml").read_text())
    base = tomllib.loads((C1 / "experimental" / shard["inherits"]).read_text())
    inventory = json.loads((C1 / "inventory.json").read_text())
    bindings = tomllib.loads((C1 / "data-bindings-bitmaps.toml").read_text())
    profile = bindings["profile"]
    assert shard["release"] == profile["release"] == inventory["release"] == reference["release"] == "8.12.0"
    assert shard["server_commit"] == profile["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]
    assert reference["runtime"]["platform"] == "linux/amd64"
    assert shard["model"]["bitmap_default_roaring"] is profile["bitmap_default_roaring"] is False

    rows = {row["name"]: row for row in inventory["commands"] if row["family"] == "bitmap"}
    typed = {row["inventory_entry"]: row for row in bindings["forms"]}
    forms = shard["forms"]
    delta = shard["counts"]
    assert forms.keys() == {"getbit", "setbit", "bitcount"}
    assert shard["exclusions"]["commands"] == sorted(rows.keys() - forms.keys())
    assert delta["first_byte_routes"] == delta["added_mixed_names"] == len(forms) == 3
    for key in ("mixed_unbatched_names", "mixed_clean_exec_names_with_controls"):
        assert delta[key] == base["counts"][key] + len(forms)
    for name, form in forms.items():
        row = rows[name]
        assert form["argv"] == typed[name]["form"]
        assert row["source"] in typed[name]["redis_source"]
        assert profile["inventory_profile"] in row["profiles"]
        assert (form["handler"], form["registry_arity"]) == (row["handler"], row["arity"])
    print("Release, commit, runtime and all three bitmap registry bindings agree")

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
                path = rows[name]["source"]
                command = json.load(source.extractfile(f"redis-{shard['server_commit']}/{path}"))[name.upper()]
                assert (command["function"], command["arity"]) == (form["handler"], form["registry_arity"])
                if name == "bitcount":
                    bounds = command["arguments"][1]
                    assert bounds["optional"] and [item["name"] for item in bounds["arguments"]] == ["start", "end", "unit"]
                    unit = bounds["arguments"][2]
                    assert unit["optional"] and [item["token"] for item in unit["arguments"]] == ["BYTE", "BIT"]
        print(f"Full release SHA-256 and {len(paths)} cited files match the pinned source")
    return shard["empirical"]


def compare(client, case):
    wire = bytes(case["bytes"])
    client.connection.sendall(wire)
    actual = [client.read_reply() for _ in case["replies"]]
    assert actual == case["replies"], (wire, actual, case["replies"])


def check_store(client, rows):
    for key, value in rows:
        client.check_value(bytes(key), value)
    assert client.request(b"DBSIZE") == sum(value is not None for _, value in rows)


def probe(path, reference, checked, bulk_limit):
    with connect(path) as writer, connect(path) as reader:
        client, observer = Client(writer), Client(reader)
        with client.input, observer.input:
            info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
            assert f"redis_version:{reference['release']}".encode() in info
            assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
            for key, value in [(b"bitmap-default-roaring", b"no"),
                               (b"proto-max-bulk-len", str(bulk_limit).encode())]:
                assert client.request(b"CONFIG", b"GET", key) == [{"bulk": list(key)}, {"bulk": list(value)}]

            assert client.request(b"DBSIZE") == 0
            compare(client, checked["plain"])
            check_store(client, checked["store"])
            assert client.request(b"FLUSHDB") == "OK"

            compare(client, checked["queue"])
            compare(observer, checked["before"])
            assert observer.request(b"DBSIZE") == 0
            compare(client, checked["exec"])
            compare(observer, checked["after"])
            check_store(observer, checked["store"])
            assert client.request(b"FLUSHDB") == "OK"

            assert client.request(b"SET", b"k", b"\x80\x01") == "OK"
            for case in checked["boundary"] + [checked["rejected_exec"]]:
                compare(client, case)
                check_store(client, [(list(b"k"), {"string": [0x80, 1]})])

            # These upstream commands are outside the phase 3 model.
            assert client.request(b"BITPOS", b"k", b"1") == 0
            assert client.request(b"BITOP", b"AND", b"k", b"k") == 2
            for command in (b"BITFIELD", b"BITFIELD_RO"):
                assert client.request(command, b"k", b"GET", b"u1", b"0") == [1]
            check_store(client, [(list(b"k"), {"string": [0x80, 1]})])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path)
    parser.add_argument("--source-archive", type=Path)
    args = parser.parse_args()
    if (args.release_archive is None) != (args.source_archive is None):
        parser.error("provide both the full release archive and the pinned commit archive")

    reference = json.loads((C1 / "reference.json").read_text())
    evidence = check_pins(reference, args.release_archive, args.source_archive)
    checked, = lean_cases("WireBitmapsDifferential.lean")
    assert len(checked["plain"]["replies"]) == evidence["unbatched_frame_replies"]
    assert len(checked["queue"]["replies"]) + len(checked["exec"]["replies"]) == evidence["exec_frame_replies"]
    assert len(checked["exec"]["replies"][0]) == evidence["exec_fifo_replies"]
    assert len(checked["boundary"]) == evidence["boundary_pipelines"]
    runtime = reference["runtime"]
    bulk_limit = evidence["proto_max_bulk_len"]
    with TemporaryDirectory(prefix="redis-wire-bitmaps-") as directory:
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
    print(f"Redis {reference['release']}: {evidence['unbatched_frame_replies']} unbatched and "
          f"{evidence['exec_frame_replies']} transaction frame replies, including the "
          f"{evidence['exec_fifo_replies']}-item EXEC array, both full final fixture stores, "
          f"two second-client reads, {evidence['boundary_pipelines']} boundary pipelines, "
          "one excluded transaction and four excluded command probes matched")


if __name__ == "__main__":
    main()
