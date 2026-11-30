#!/usr/bin/env python3
"""Compare the scoped keyspace frames with the pinned Redis OSS runtime."""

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
    shard = tomllib.loads((C1 / "experimental/wire-keyspace.toml").read_text())
    base = tomllib.loads((C1 / "experimental/wire-foundation.toml").read_text())
    inventory = json.loads((C1 / "inventory.json").read_text())
    bindings = tomllib.loads((C1 / "data-bindings-keyspace.toml").read_text())
    assert shard["release"] == bindings["profile"]["release"] == inventory["release"] == reference["release"] == "8.12.0"
    assert shard["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]
    assert reference["runtime"]["platform"] == "linux/amd64"

    rows = {row["name"]: row for row in inventory["commands"]}
    typed = {row["inventory_entry"]: row for row in bindings["forms"]}
    forms = shard["forms"]
    delta = shard["counts"]
    assert forms.keys() == typed.keys()
    assert delta["first_byte_routes"] == delta["added_mixed_names"] == len(forms) == 7
    for profile in ("mixed_unbatched_names", "mixed_clean_exec_names_with_controls"):
        assert delta[profile] == base["counts"][profile] + len(forms)
    for name, form in forms.items():
        row = rows[name]
        assert row["source"] in typed[name]["redis_source"]
        assert bindings["profile"]["inventory_profile"] in row["profiles"]
        assert (form["handler"], form["registry_arity"]) == (row["handler"], row["arity"])
    print(f"Release, commit, runtime and all {len(forms)} keyspace registry bindings agree")

    if release_archive is not None:
        with release_archive.open("rb") as archive:
            assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
        paths = {path for form in typed.values() for path in form["redis_source"]}
        with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
            for path in sorted(paths):
                released = release.extractfile(f"redis-{shard['release']}/{path}").read()
                pinned = source.extractfile(f"redis-{shard['server_commit']}/{path}").read()
                assert released == pinned, path
            for name, form in forms.items():
                path = rows[name]["source"]
                command = json.load(source.extractfile(f"redis-{shard['server_commit']}/{path}"))[name.upper()]
                assert (command["function"], command["arity"]) == (form["handler"], form["registry_arity"])
        print(f"Full release SHA-256 and {len(paths)} cited files match the pinned source")
    return shard["empirical"]


def compare(client, case):
    client.connection.sendall(bytes(case["bytes"]))
    actual = [client.read_reply() for _ in case["replies"]]
    assert actual == case["replies"], (bytes(case["bytes"]), actual, case["replies"])


def probe(path, reference, checked):
    with connect(path) as connection:
        client = Client(connection)
        with client.input:
            info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
            assert f"redis_version:{reference['release']}".encode() in info
            assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
            for case in checked["cases"]:
                assert client.request(b"DBSIZE") == 0
                compare(client, case)
                for key, value in checked["store"]:
                    client.check_value(bytes(key), value)
                assert client.request(b"DBSIZE") == sum(value is not None for _, value in checked["store"])
                assert client.request(b"FLUSHDB") == "OK"
            for case in checked["boundary"]:
                assert client.request(b"SET", b"src", b"seed") == "OK"
                compare(client, case)
                client.check_value(b"src", {"string": list(b"seed")})
                assert client.request(b"DBSIZE") == (2 if case["replies"][-1] is not None else 1)
                assert client.request(b"FLUSHDB") == "OK"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path)
    parser.add_argument("--source-archive", type=Path)
    args = parser.parse_args()
    if (args.release_archive is None) != (args.source_archive is None):
        parser.error("provide both the full release archive and the pinned commit archive")

    reference = json.loads((C1 / "reference.json").read_text())
    evidence = check_pins(reference, args.release_archive, args.source_archive)
    checked, = lean_cases("WireKeyspaceDifferential.lean")
    plain, batched = checked["cases"]
    assert len(plain["replies"]) == evidence["unbatched_frame_replies"]
    assert len(batched["replies"]) == evidence["exec_frame_replies"]
    assert len(batched["replies"][-2]) == evidence["exec_fifo_replies"]
    assert len(checked["boundary"]) == evidence["boundary_pipelines"]
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-wire-keyspace-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            probe(Path(directory) / "redis.sock", reference, checked)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    supported = len(plain["replies"]) + len(batched["replies"])
    print(f"Redis {reference['release']}: {supported} frame replies, including the "
          f"{len(batched['replies'][-2])}-item EXEC array, and both full fixture stores matched, "
          f"plus {len(checked['boundary'])} boundary pipelines")


if __name__ == "__main__":
    main()
