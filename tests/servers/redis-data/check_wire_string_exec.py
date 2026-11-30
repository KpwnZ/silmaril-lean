#!/usr/bin/env python3
"""Compare the Lean-checked mixed EXEC fixture with the pinned Redis image."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, ROOT, TEST, Client, connect


def fixture():
    return json.loads(subprocess.check_output([
        "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
        "--run", str(TEST / "WireStringExecDifferential.lean"),
    ], cwd=ROOT, text=True))


def send(client, group):
    client.connection.sendall(bytes(group["bytes"]))
    return [client.read_reply() for _ in group["ids"]]


def normalize_store(store):
    normalized = []
    for key, value in store:
        if value is not None:
            value = {
                kind: sorted(contents) if kind in ("hash", "set") else contents
                for kind, contents in value.items()
            }
        normalized.append([key, value])
    return normalized


def compare(a, b, frames, profile, expected):
    assert a.request(b"DBSIZE") == 0
    queued, exec_frame, observer = frames
    acks = send(a, queued)
    if profile == "before":
        read = send(b, observer)
        batch = send(a, exec_frame)
    else:
        batch = send(a, exec_frame)
        read = send(b, observer)

    replies = acks + batch + read
    store = [[key, b.lookup(bytes(key))] for key, _ in expected[0]["store"]]
    key_count = b.request(b"DBSIZE")
    assert key_count == sum(value is not None for _, value in store)
    assert any(
        replies == outcome["replies"] and store == normalize_store(outcome["store"])
        for outcome in expected
    ), (profile, replies, store)
    return {"observer": profile, "ids": [i for group in frames for i in group["ids"]],
            "replies": replies, "store": store, "dbsize": key_count}


def probe(path, release, checked):
    with connect(path) as left, connect(path) as right:
        a, b = Client(left), Client(right)
        with a.input, b.input:
            info = bytes(a.request(b"INFO", b"server")["bulk"]).splitlines()
            assert f"redis_version:{release}".encode() in info
            assert b"redis_mode:standalone" in info
            before = compare(a, b, checked["frames"], "before", checked["before"])
            assert a.request(b"FLUSHDB") == "OK"
            after = compare(a, b, checked["frames"], "after", checked["after"])
            return [before, after]


def main():
    checked = fixture()
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-wire-string-exec-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            results = probe(Path(directory) / "redis.sock", reference["release"], checked)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(json.dumps({"release": reference["release"], "image": runtime["image"], "results": results},
                     indent=2))


if __name__ == "__main__":
    main()
