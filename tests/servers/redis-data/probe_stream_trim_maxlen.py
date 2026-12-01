#!/usr/bin/env python3
"""Probe exact XTRIM MAXLEN on the pinned Redis image, independently of Lean.

These checks are empirical. They do not run the Lean model. Streams have no consumer
groups, and every XTRIM uses the default or explicit KEEPREF policy, with no `~` or LIMIT.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


FUTURE = 99999999999999
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
RANGE = {"error": "ERR value is not an integer or out of range"}
NEGATIVE = {"error": "ERR The MAXLEN argument must be >= 0."}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}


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


def info(client, key):
    reply = client.request(b"XINFO", b"STREAM", key)
    return dict(zip((bytes(k["bulk"]).decode() for k in reply[0::2]), reply[1::2]))


def state(client, key):
    """Key type, live entry IDs and last-generated ID: the model's observation."""
    kind = client.request(b"TYPE", key)
    if kind != "stream":
        return kind, None, None
    ids = [text(item[0]) for item in client.request(b"XRANGE", key, b"-", b"+")]
    reverse = [text(item[0]) for item in client.request(b"XREVRANGE", key, b"+", b"-")]
    assert reverse == ids[::-1] and client.request(b"XLEN", key) == len(ids), key
    return kind, ids, text(info(client, key)["last-generated-id"])


def xtrim(client, key, maxlen, *spelling):
    """`spelling` is `()`, `("=",)`, or either with KEEPREF placed before MAXLEN only."""
    if spelling and spelling[0] == "KEEPREF-first":
        argv = [b"KEEPREF", b"MAXLEN", *map(b, spelling[1:]), b(maxlen)]
    else:
        argv = [b"MAXLEN", *map(b, spelling), b(maxlen)]
    return client.request(b"XTRIM", key, *argv)


def expect(client, key, maxlen, reply, after=None, *spelling):
    """Check reply, the observable state after, and that dirty moves by the count."""
    before, prior = dirty(client), state(client, key)
    assert (got := xtrim(client, key, maxlen, *spelling)) == reply, (key, maxlen, spelling, got)
    if isinstance(reply, int) and reply > 0:
        kind, ids, last = prior
        assert state(client, key) == (kind, after, last), (key, maxlen, spelling)
        assert dirty(client) == before + reply, (key, maxlen)
    else:
        assert state(client, key) == prior, (key, maxlen, spelling)
        assert dirty(client) == before, (key, maxlen, spelling)


def fill(client, key, count, ms=1):
    ids = [f"{ms}-{seq}" for seq in range(1, count + 1)]
    for id_ in ids:
        assert client.request(b"XADD", key, b(id_), b"f", b"v") == bulk(id_)
    return ids


SPELLINGS = [(), ("=",), ("KEEPREF-first",), ("KEEPREF-first", "=")]


def missing(client):
    for spelling in SPELLINGS:
        for maxlen in (0, 1, 2**63 - 1):
            expect(client, b"absent", maxlen, 0, None, *spelling)
    assert client.request(b"EXISTS", b"absent") == 0


def wrong_type(client):
    assert client.request(b"SET", b"str", b"{") == "OK"
    for spelling in SPELLINGS:
        expect(client, b"str", 0, WRONG_TYPE, None, *spelling)
        # The count is parsed before the key lookup, so range errors win over WRONGTYPE.
        expect(client, b"str", 2**63, RANGE, None, *spelling)
    expect(client, b"absent", 2**63, RANGE)
    assert client.request(b"GET", b"str") == bulk("{")


def negative_omitted(client):
    # Outside the model: Data.Error has no constructor for this reply. Recorded only.
    assert client.request(b"SET", b"neg", b"{") == "OK"
    assert xtrim(client, b"neg", -1) == NEGATIVE
    assert xtrim(client, b"absent", -1) == NEGATIVE


def noop(client):
    ids = fill(client, b"short", 3)
    for spelling in SPELLINGS:
        for maxlen in (3, 4, 2**63 - 1):
            expect(client, b"short", maxlen, 0, None, *spelling)
    assert state(client, b"short") == ("stream", ids, ids[-1])


def order(client):
    for index, spelling in enumerate(SPELLINGS):
        key = b(f"order{index}")
        ids = fill(client, key, 6)
        # A tombstone in the middle and a retained last-generated ID above the live ones.
        assert client.request(b"XDEL", key, b(ids[2]), b(ids[5])) == 2
        live = [ids[0], ids[1], ids[3], ids[4]]
        assert state(client, key) == ("stream", live, ids[5])
        expect(client, key, 3, 1, live[1:], *spelling)
        expect(client, key, 1, 2, live[3:], *spelling)
        expect(client, key, 1, 0, None, *spelling)


def layout(client):
    """The same logical trims on different node sizes give the same observations."""
    observed = []
    for size in (1, 2, 7, 100):
        assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b(size)) == "OK"
        key = b(f"layout{size}")
        ids = fill(client, key, 250)
        assert client.request(b"XDEL", key, b(ids[10]), b(ids[200])) == 2
        live = [id_ for id_ in ids if id_ not in (ids[10], ids[200])]
        steps = []
        for maxlen in (247, 230, 120, 119, 5, 0):
            removed = max(len(live) - maxlen, 0)
            after = live[removed:]
            expect(client, key, maxlen, removed, after)
            live = after
            steps.append((removed, state(client, key)))
        observed.append(steps)
    assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b"100") == "OK"
    assert all(steps == observed[0] for steps in observed)


def full(client):
    ids = fill(client, b"full", 4, ms=FUTURE)
    expect(client, b"full", 0, 4, [])
    assert client.request(b"EXISTS", b"full") == 1
    assert client.request(b"TYPE", b"full") == "stream"
    assert client.request(b"XLEN", b"full") == 0
    assert client.request(b"GET", b"full") == WRONG_TYPE
    assert state(client, b"full") == ("stream", [], ids[-1])
    expect(client, b"full", 0, 0)


def later_xadd(client):
    ids = fill(client, b"later", 3, ms=FUTURE)
    assert xtrim(client, b"later", 0) == 3
    # Trimmed IDs, and IDs at or below the retained last-generated ID, are still refused.
    for id_ in (ids[0], ids[-1], f"{FUTURE - 1}-*"):
        assert client.request(b"XADD", b"later", b(id_), b"f", b"v") == SMALLER, id_
    assert state(client, b"later") == ("stream", [], ids[-1])
    # Generated IDs continue from the retained last-generated ID, not from the clock.
    assert client.request(b"XADD", b"later", b"*", b"f", b"v") == bulk(f"{FUTURE}-4")
    assert client.request(b"XADD", b"later", b(f"{FUTURE}-*"), b"f", b"v") == bulk(f"{FUTURE}-5")
    assert client.request(b"XADD", b"later", b"NOMKSTREAM", b"*", b"f", b"v") == bulk(f"{FUTURE}-6")
    assert xtrim(client, b"later", 1) == 2
    assert client.request(b"XADD", b"later", b(f"{FUTURE + 1}-0"), b"f", b"v") == bulk(f"{FUTURE + 1}-0")
    assert state(client, b"later") == ("stream", [f"{FUTURE}-6", f"{FUTURE + 1}-0"], f"{FUTURE + 1}-0")
    # DEL still removes the drained key, after which XADD starts from 0-0 again.
    assert xtrim(client, b"later", 0) == 2
    assert client.request(b"DEL", b"later") == 1
    assert client.request(b"XADD", b"later", b"0-*", b"f", b"v") == bulk("0-1")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-trim-maxlen-") as directory:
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
                    server = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(server)
                    for scenario in (missing, wrong_type, negative_omitted, noop, order, layout,
                                     full, later_xadd):
                        scenario(client)
                        print(f"Redis 8.12.0 XTRIM MAXLEN probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
