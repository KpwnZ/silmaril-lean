#!/usr/bin/env python3
"""Compare decoded stream steps with the pinned Redis standalone-core runtime."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, Client, connect


class StreamClient(Client):
    def lookup(self, key):
        if self.request(b"TYPE", key) != "stream":
            return super().lookup(key)
        info = self.request(b"XINFO", b"STREAM", key)
        fields = {bytes(name["bulk"]): value for name, value in zip(info[::2], info[1::2])}
        return {
            "stream": self.request(b"XRANGE", key, b"-", b"+"),
            "lastGenerated": bytes(fields[b"last-generated-id"]["bulk"]).decode("ascii"),
        }


def check_bindings(cases, reference):
    ledger = tomllib.loads((C1 / "data-bindings-streams.toml").read_text())
    inventory = json.loads((C1 / ledger["inventory"]).read_text())
    rows = {row["name"]: row for row in inventory["commands"]}
    forms = ledger["forms"]
    names = {form["inventory_entry"] for form in forms}
    scaffolding = {"set", "del", "get", "mget", "lpush"}
    commands = {bytes(case["argv"][0]).decode().lower() for case in cases}
    assert len(names) == len(forms) and commands == names | scaffolding
    assert ledger["profile"]["release"] == inventory["release"] == reference["release"]
    assert ledger["pin"]["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert ledger["pin"]["docs_commit"] == reference["documentation"]["commit"]
    defs = (ROOT / ledger["model"]["defs"]).read_text().splitlines()
    files = ledger["source_sha256"]
    docs = ledger["docs_sha256"]
    for form in forms:
        row = rows[form["inventory_entry"]]
        assert row["family"] == "stream" and ledger["profile"]["inventory_profile"] in row["profiles"]
        assert row["source"] in form["redis_source"]
        assert all(path in files for path in form["redis_source"]) and form["docs"] in docs
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in defs)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")
    return ledger["empirical"]["stream_node_max_entries"]


def check_runtime(cases, sock, release):
    with connect(sock) as connection:
        client = StreamClient(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{release}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        for index, case in enumerate(cases, 1):
            args = [bytes(arg) for arg in case["argv"]]
            expected = case["reply"]
            actual = client.request(*args)
            assert actual == expected, (index, args, actual, expected)
            count = sum(item["value"] is not None for item in case["store"])
            assert client.request(b"DBSIZE") == count, (index, args, count)
            for item in case["store"]:
                key, expected = bytes(item["key"]), item["value"]
                actual = client.lookup(key)
                assert actual == expected, (index, args, key, actual, expected)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    output = subprocess.check_output([
        os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", TEST / "StreamDifferential.lean",
    ], text=True, cwd=ROOT)
    cases = [json.loads(line) for line in output.splitlines()]
    for node_size in check_bindings(cases, reference):
        with TemporaryDirectory(prefix="redis-streams-") as directory:
            container = subprocess.check_output([
                "docker", "run", "--rm", "-d", "--network", "host",
                "--platform", runtime["platform"], "--entrypoint", "redis-server",
                "--user", f"{os.getuid()}:{os.getgid()}",
                "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
                "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                "--save", "", "--appendonly", "no", "--stream-node-max-entries", str(node_size),
            ], text=True).strip()
            try:
                check_runtime(cases, Path(directory) / "redis.sock", reference["release"])
            finally:
                subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
        print(f"Redis {reference['release']}: matched {len(cases)} steps with stream-node-max-entries={node_size}")


if __name__ == "__main__":
    main()
