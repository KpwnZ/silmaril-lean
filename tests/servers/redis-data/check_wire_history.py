#!/usr/bin/env python3
"""Check the two-client WireHistory fixture against the pinned Redis runtime."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


def bulk(value):
    return {"bulk": list(value)}


def inline(client, frame):
    client.connection.sendall(frame)
    return client.read_reply()


def probe(path, release):
    with connect(path) as left, connect(path) as right:
        a, b = Client(left), Client(right)
        info = bytes(a.request(b"INFO", b"server")["bulk"])
        assert f"redis_version:{release}\r\n".encode() in info
        # Follow the interleaving in WireHistory.Checks.
        assert inline(a, b"rPuSh q x\r\n") == 1
        assert inline(b, b"SADD s a b\r\n") == 2
        assert a.request(b"HSET", b"h", b"a", b"x", b"b", b"y") == 2
        pairs = inline(a, b"HGETALL h\r\n")
        assert pairs in [[bulk(b"a"), bulk(b"x"), bulk(b"b"), bulk(b"y")],
                         [bulk(b"b"), bulk(b"y"), bulk(b"a"), bulk(b"x")]], pairs
        deleted = a.request(b"HGETDEL", b"h", b"FIELDS", b"2", b"a", b"a")
        assert deleted == [bulk(b"x"), None], deleted
        popped = b.request(b"SPOP", b"s", b"2")
        assert popped in [[bulk(b"a"), bulk(b"b")], [bulk(b"b"), bulk(b"a")]], popped
        final = {key.decode(): a.lookup(key) for key in [b"q", b"h", b"s"]}
        assert final == {"q": {"list": [[120]]}, "h": {"hash": [[[98], [121]]]}, "s": None}, final
        assert a.request(b"DBSIZE") == 2
        a.input.close()
        b.input.close()
        return {"HGETALL": pairs, "HGETDEL": deleted, "SPOP": popped, "final": final}


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-wire-history-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            result = probe(Path(directory) / "redis.sock", reference["release"])
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(json.dumps({"release": reference["release"], "image": runtime["image"], **result}, indent=2))


if __name__ == "__main__":
    main()
