#!/usr/bin/env python3
"""Compare Lean's foundation frames with the pinned Redis OSS standalone image."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, Client, connect


def fixture():
    result = subprocess.run([
        os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", str(TEST / "WireFoundationDifferential.lean"),
    ], cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    return json.loads(result.stdout)


def check_pins(reference):
    shard = tomllib.loads((C1 / "experimental/wire-foundation.toml").read_text())
    inventory = json.loads((C1 / "inventory.json").read_text())
    assert shard["release"] == inventory["release"] == reference["release"] == "8.12.0"
    assert shard["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]
    assert reference["runtime"]["platform"] == "linux/amd64"
    foundation = tomllib.loads((C1 / "data-bindings.toml").read_text())
    forms = {form["inventory_entry"]: form["form"] for form in foundation["forms"]}
    rows = {row["name"]: row for row in inventory["commands"]}
    assert set(shard["forms"]) == forms.keys() - {"lpush", "lpop"}
    for name, form in shard["forms"].items():
        assert "standalone-core" in rows[name]["profiles"]
        assert forms[name] == form


def compare(client, case):
    client.connection.sendall(bytes(case["bytes"]))
    actual = [client.read_reply() for _ in case["replies"]]
    assert actual == case["replies"], (actual, case["replies"])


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
                assert client.request(b"DBSIZE") == sum(v is not None for _, v in checked["store"])
                assert client.request(b"FLUSHDB") == "OK"
            for case in checked["boundary"]:
                assert client.request(b"SET", b"b", b"seed") == "OK"
                compare(client, case)
                client.check_value(b"b", {"string": case["value"]})
                assert client.request(b"DBSIZE") == 1
                assert client.request(b"FLUSHDB") == "OK"


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    check_pins(reference)
    checked = fixture()
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-wire-foundation-") as directory:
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
    supported = sum(len(case["replies"]) for case in checked["cases"])
    print(f"Redis {reference['release']}: {supported} frame replies and both full fixture stores matched, "
          f"plus {len(checked['boundary'])} boundary pipelines")


if __name__ == "__main__":
    main()
