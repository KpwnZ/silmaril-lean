#!/usr/bin/env python3
"""Probe generated XADD IDs on the pinned Redis image, independently of Lean.

These checks are empirical. They do not run the Lean model. The server clock cannot be
set, so clock regression is exercised by stream IDs whose milliseconds part is far in
the future.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


MAX = 2**64 - 1
FUTURE = 99999999999999
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
ZERO = {"error": "ERR The ID specified in XADD must be greater than 0-0"}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}
EXHAUSTED = {"error": "ERR The stream has exhausted the last possible ID, unable to add more items"}


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


def bulk(text):
    return {"bulk": list(b(text))}


def text(reply):
    return bytes(reply["bulk"]).decode()


def dirty(client):
    info = bytes(client.request(b"INFO", b"persistence")["bulk"])
    return int(next(line.split(b":")[1] for line in info.splitlines()
                    if line.startswith(b"rdb_changes_since_last_save:")))


def state(client, key):
    """Key type, live entry IDs and last-generated ID."""
    kind = client.request(b"TYPE", key)
    if kind != "stream":
        return kind, None, None
    ids = [text(item[0]) for item in client.request(b"XRANGE", key, b"-", b"+")]
    info = client.request(b"XINFO", b"STREAM", key)
    fields = dict(zip((bytes(k["bulk"]) for k in info[0::2]), info[1::2]))
    return kind, ids, text(fields[b"last-generated-id"])


def xadd(client, key, *options, id_="*"):
    return client.request(b"XADD", key, *map(b, options), b(id_), b"f", b"v")


def expect(client, key, reply, *options, id_="*", changes=None):
    before, prior = dirty(client), state(client, key)
    assert (got := xadd(client, key, *options, id_=id_)) == reply, (key, id_, got, reply)
    if isinstance(reply, dict) and "error" in reply or reply is None:
        assert state(client, key) == prior, (key, id_)
        assert dirty(client) == before, (key, id_)
    elif changes is not None:
        assert dirty(client) == before + changes, (key, id_)


def server_ms(client):
    seconds, micros = (int(text(part)) for part in client.request(b"TIME"))
    return seconds * 1000 + micros // 1000


def missing(client):
    expect(client, b"m-null", None, "NOMKSTREAM")
    expect(client, b"m-null", None, "NOMKSTREAM", id_="0-*")
    assert client.request(b"EXISTS", b"m-null") == 0
    expect(client, b"m0", bulk("0-1"), id_="0-*", changes=1)
    expect(client, b"m5", bulk("5-0"), id_="5-*", changes=1)
    expect(client, b"mmax", bulk(f"{MAX}-0"), id_=f"{MAX}-*", changes=1)
    lo = server_ms(client)
    reply = xadd(client, b"mauto")
    hi = server_ms(client)
    ms, seq = map(int, text(reply).split("-"))
    assert lo <= ms <= hi and seq == 0, (lo, reply, hi)
    assert state(client, b"mauto") == ("stream", [text(reply)], text(reply))


def wrong_type(client):
    assert client.request(b"SET", b"str", b"{") == "OK"
    expect(client, b"str", WRONG_TYPE, id_="0-*")
    expect(client, b"str", WRONG_TYPE, "NOMKSTREAM")
    expect(client, b"str", WRONG_TYPE)
    # A fully explicit 0-0 is rejected before the key lookup.
    expect(client, b"str", ZERO, id_="0-0")
    assert client.request(b"GET", b"str") == bulk("{")


def clock(client):
    # Last ID ahead of the server clock: `*` increments the sequence.
    assert xadd(client, b"ahead", id_=f"{FUTURE}-5") == bulk(f"{FUTURE}-5")
    expect(client, b"ahead", bulk(f"{FUTURE}-6"), changes=1)
    # Sequence carry into the milliseconds part.
    assert xadd(client, b"carry", id_=f"{FUTURE}-{MAX}") == bulk(f"{FUTURE}-{MAX}")
    expect(client, b"carry", bulk(f"{FUTURE + 1}-0"))
    assert state(client, b"carry")[1] == [f"{FUTURE}-{MAX}", f"{FUTURE + 1}-0"]
    # Derivation reads the retained last-generated ID after deletion.
    assert xadd(client, b"retained", id_=f"{FUTURE}-5") == bulk(f"{FUTURE}-5")
    assert client.request(b"XDEL", b"retained", b(f"{FUTURE}-5")) == 1
    assert state(client, b"retained") == ("stream", [], f"{FUTURE}-5")
    expect(client, b"retained", SMALLER, id_=f"{FUTURE - 1}-*")
    expect(client, b"retained", bulk(f"{FUTURE}-6"))
    expect(client, b"retained", bulk(f"{FUTURE}-7"), id_=f"{FUTURE}-*")


def milliseconds(client):
    assert xadd(client, b"ms", id_="7-3") == bulk("7-3")
    expect(client, b"ms", SMALLER, id_="6-*")
    expect(client, b"ms", bulk("7-4"), id_="7-*", changes=1)
    expect(client, b"ms", bulk("8-0"), id_="8-*")
    assert xadd(client, b"ms-full", id_=f"7-{MAX}") == bulk(f"7-{MAX}")
    expect(client, b"ms-full", SMALLER, id_="7-*")
    expect(client, b"ms-full", bulk("8-0"), id_="8-*")


def exhausted(client):
    assert xadd(client, b"top", id_=f"{MAX}-{MAX - 1}") == bulk(f"{MAX}-{MAX - 1}")
    expect(client, b"top", bulk(f"{MAX}-{MAX}"))
    for id_ in ["*", "0-*", f"{MAX}-*"]:
        expect(client, b"top", EXHAUSTED, id_=id_)
        expect(client, b"top", EXHAUSTED, "NOMKSTREAM", id_=id_)
    assert xadd(client, b"top-ms", id_=f"{MAX}-0") == bulk(f"{MAX}-0")
    expect(client, b"top-ms", bulk(f"{MAX}-1"), id_=f"{MAX}-*")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-generated-ids-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            with connect(Path(directory) / "redis.sock") as connection:
                client = Client(connection)
                with client.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                    for scenario in (missing, wrong_type, clock, milliseconds, exhausted):
                        scenario(client)
                        print(f"Redis 8.12.0 generated-ID probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
