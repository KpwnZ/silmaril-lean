#!/usr/bin/env python3
"""Replay the Lean-checked binary pipelines against the pinned Redis runtime."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, ROOT, TEST, Client, connect


def lean_fixture():
    return json.loads(subprocess.check_output([
        "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", str(TEST / "WireStringHistoryDifferential.lean"),
    ], cwd=ROOT, text=True))


def normalize(value):
    if value is not None:
        for kind in ("hash", "set"):
            if kind in value:
                return {kind: sorted(value[kind])}
    return value


def probe(path, release, fixture):
    with connect(path) as left, connect(path) as right:
        a, b = Client(left), Client(right)
        with a.input, b.input:
            info = bytes(a.request(b"INFO", b"server")["bulk"])
            assert f"redis_version:{release}\r\n".encode() in info

            replies, ids = [], []
            for client, pipeline in zip([a, b], fixture["pipelines"], strict=True):
                client.connection.sendall(bytes(pipeline["bytes"]))
                replies.extend(client.read_reply() for _ in pipeline["ids"])
                ids.extend(pipeline["ids"])

            expected = fixture["outcomes"]
            store = [(key, a.lookup(bytes(key))) for key, _ in expected[0]["store"]]
            key_count = a.request(b"DBSIZE")
            assert key_count == sum(value is not None for _, value in store)
            assert any(
                replies == candidate["replies"]
                and store == [(key, normalize(value)) for key, value in candidate["store"]]
                for candidate in expected
            ), (ids, replies, store)

            # The clean model rejects the entire log. Redis returns an arity error
            # and reads the next frame using the store that already contains q.
            a.connection.sendall(bytes(fixture["rejectedPipeline"]))
            rejected = [a.read_reply(), a.read_reply()]
            assert rejected == [{"error": "ERR wrong number of arguments for 'incr' command"}, 1]
            return {"ids": ids, "replies": replies, "store": store, "dbsize": key_count,
                    "rejected_pipeline_replies": rejected}


def main():
    fixture = lean_fixture()
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-wire-string-history-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            result = probe(Path(directory) / "redis.sock", reference["release"], fixture)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(json.dumps({"release": reference["release"], "image": runtime["image"], **result}, indent=2))


if __name__ == "__main__":
    main()
