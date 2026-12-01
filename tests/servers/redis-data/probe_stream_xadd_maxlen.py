#!/usr/bin/env python3
"""Probe explicit-ID XADD with exact MAXLEN on the pinned Redis image, independently of Lean.

These checks are empirical. They do not run the Lean model. Streams have no consumer groups.
Every XADD uses a fully explicit `<ms>-<seq>` ID, an exact MAXLEN (implicit or `=`), and the
default or explicit KEEPREF policy, with no NOMKSTREAM, MINID, `~`, LIMIT or IDMP.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


FUTURE = 99999999999999
MAX = 2**64 - 1
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
RANGE = {"error": "ERR value is not an integer or out of range"}
NEGATIVE = {"error": "ERR The MAXLEN argument must be >= 0."}
ZERO = {"error": "ERR The ID specified in XADD must be greater than 0-0"}
EXHAUSTED = {"error": "ERR The stream has exhausted the last possible ID, unable to add more items"}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


def bulk(text):
    return {"bulk": list(b(text))}


def text(reply):
    return bytes(reply["bulk"]).decode()


def info(client, key):
    reply = client.request(b"XINFO", b"STREAM", key)
    return dict(zip((bytes(k["bulk"]).decode() for k in reply[0::2]), reply[1::2]))


def state(client, key):
    """Key type, live entries with fields, and last-generated ID: the model's observation."""
    kind = client.request(b"TYPE", key)
    if kind != "stream":
        return kind, None, None
    entries = [(text(item[0]), [bytes(x["bulk"]) for x in item[1]])
               for item in client.request(b"XRANGE", key, b"-", b"+")]
    reverse = [text(item[0]) for item in client.request(b"XREVRANGE", key, b"+", b"-")]
    assert reverse == [id_ for id_, _ in entries][::-1], key
    assert client.request(b"XLEN", key) == len(entries), key
    return kind, entries, text(info(client, key)["last-generated-id"])


SPELLINGS = [(), ("=",), ("KEEPREF-first",), ("KEEPREF-first", "=")]


def xadd(client, key, maxlen, id_, fields=(b"f", b"v"), spelling=()):
    """`spelling` is `()`, `("=",)`, or either with KEEPREF placed before MAXLEN only."""
    if spelling and spelling[0] == "KEEPREF-first":
        argv = [b"KEEPREF", b"MAXLEN", *map(b, spelling[1:]), b(maxlen)]
    else:
        argv = [b"MAXLEN", *map(b, spelling), b(maxlen)]
    return client.request(b"XADD", key, *argv, b(id_), *fields)


def model(prior, maxlen, id_, fields=(b"f", b"v")):
    """The state the model predicts after a successful append-then-trim."""
    _, entries, _ = prior if prior[0] == "stream" else ("stream", [], "0-0")
    entries = entries + [(id_, list(fields))]
    return "stream", entries[max(len(entries) - maxlen, 0):], id_


def accept(client, key, maxlen, id_, fields=(b"f", b"v"), spelling=()):
    prior = state(client, key)
    assert (got := xadd(client, key, maxlen, id_, fields, spelling)) == bulk(id_), (key, got)
    assert state(client, key) == model(prior, maxlen, id_, fields), (key, maxlen, id_)


def reject(client, key, maxlen, id_, error, spelling=()):
    prior = state(client, key)
    assert (got := xadd(client, key, maxlen, id_, spelling=spelling)) == error, (key, id_, got)
    assert state(client, key) == prior, (key, maxlen, id_)


def fill(client, key, count, ms=1):
    ids = [f"{ms}-{seq}" for seq in range(1, count + 1)]
    for id_ in ids:
        assert client.request(b"XADD", key, b(id_), b"f", b"v") == bulk(id_)
    return ids


def missing(client):
    """A missing key is created, even when MAXLEN 0 removes the new entry at once."""
    for index, spelling in enumerate(SPELLINGS):
        for maxlen in (0, 1, 2**63 - 1):
            key = b(f"absent{index}-{maxlen}")
            accept(client, key, maxlen, "5-3", spelling=spelling)
            assert client.request(b"EXISTS", key) == 1
    assert state(client, b"absent0-0") == ("stream", [], "5-3")
    assert client.request(b"XLEN", b"absent0-0") == 0


def precedence(client):
    """Count range, then 0-0, then WRONGTYPE, then exhausted, then not increasing."""
    assert client.request(b"SET", b"str", b"{") == "OK"
    for spelling in SPELLINGS:
        reject(client, b"str", 2**63, "0-0", RANGE, spelling)
        reject(client, b"str", 2**64, "1-0", RANGE, spelling)
        reject(client, b"str", 0, "0-0", ZERO, spelling)
        reject(client, b"str", 0, "1-0", WRONG_TYPE, spelling)
        reject(client, b"nothing", 2**63, "0-0", RANGE, spelling)
        reject(client, b"nothing", 0, "0-0", ZERO, spelling)
    assert client.request(b"EXISTS", b"nothing") == 0
    assert client.request(b"GET", b"str") == bulk("{")
    top = f"{MAX}-{MAX}"
    assert client.request(b"XADD", b"top", b(top), b"f", b"v") == bulk(top)
    for spelling in SPELLINGS:
        reject(client, b"top", 2**63, "1-1", RANGE, spelling)
        reject(client, b"top", 0, "0-0", ZERO, spelling)
        reject(client, b"top", 0, "1-1", EXHAUSTED, spelling)
        reject(client, b"top", 0, top, EXHAUSTED, spelling)
    ids = fill(client, b"stale", 6)
    assert client.request(b"XDEL", b"stale", b(ids[4]), b(ids[5])) == 2
    for spelling in SPELLINGS:
        for id_ in (ids[5], ids[4], ids[0], "1-0"):
            reject(client, b"stale", 0, id_, SMALLER, spelling)
        reject(client, b"stale", 2**63, ids[0], RANGE, spelling)
    assert state(client, b"stale") == ("stream", [(i, [b"f", b"v"]) for i in ids[:4]], ids[5])


def negative_omitted(client):
    # Outside the model: Data.Error has no constructor for this reply. Recorded only.
    assert client.request(b"SET", b"neg", b"{") == "OK"
    for key, id_ in ((b"neg", "1-0"), (b"neg", "0-0"), (b"negabsent", "0-0"), (b"negabsent", "1-0")):
        assert xadd(client, key, -1, id_) == NEGATIVE
    assert client.request(b"EXISTS", b"negabsent") == 0


def order(client):
    for index, spelling in enumerate(SPELLINGS):
        key = b(f"order{index}")
        ids = fill(client, key, 6)
        # A tombstone in the middle and a retained last-generated ID above the live ones.
        assert client.request(b"XDEL", key, b(ids[2]), b(ids[5])) == 2
        accept(client, key, 3, "2-0", spelling=spelling)
        accept(client, key, 2, "2-1", (b"f", b"v", b"f", b"w", b"\x00", b""), spelling)
        accept(client, key, 5, "3-0", spelling=spelling)
        accept(client, key, 3, "3-1", spelling=spelling)
        accept(client, key, 2**63 - 1, "4-0", spelling=spelling)


def layout(client):
    """The same logical appends on different node sizes give the same observations."""
    observed = []
    for size in (1, 2, 7, 100):
        assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b(size)) == "OK"
        key = b(f"layout{size}")
        ids = fill(client, key, 250)
        assert client.request(b"XDEL", key, b(ids[10]), b(ids[200])) == 2
        steps = []
        for seq, maxlen in enumerate((250, 247, 230, 120, 119, 5, 1, 0, 3), start=1):
            accept(client, key, maxlen, f"2-{seq}")
            steps.append(state(client, key))
        observed.append(steps)
    assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b"100") == "OK"
    assert all(steps == observed[0] for steps in observed)


def composition(client):
    """The state after one XADD MAXLEN equals XADD then XTRIM MAXLEN, with the XADD reply."""
    for maxlen in (0, 1, 2, 3, 6, 7):
        one, two = b(f"one{maxlen}"), b(f"two{maxlen}")
        for key in (one, two):
            ids = fill(client, key, 5)
            assert client.request(b"XDEL", key, b(ids[1])) == 1
        assert xadd(client, one, maxlen, "7-7") == bulk("7-7")
        assert client.request(b"XADD", two, b"7-7", b"f", b"v") == bulk("7-7")
        removed = client.request(b"XTRIM", two, b"MAXLEN", b(maxlen))
        assert removed == max(5 - maxlen, 0), (maxlen, removed)
        assert state(client, one) == state(client, two), maxlen


def zero(client):
    ids = fill(client, b"zero", 4)
    accept(client, b"zero", 0, f"{FUTURE}-0")
    assert client.request(b"EXISTS", b"zero") == 1
    assert client.request(b"TYPE", b"zero") == "stream"
    assert client.request(b"GET", b"zero") == WRONG_TYPE
    assert state(client, b"zero") == ("stream", [], f"{FUTURE}-0")
    assert ids
    # The maximum ID is accepted once, then nothing more can be appended.
    accept(client, b"zerotop", 0, f"{MAX}-{MAX}")
    reject(client, b"zerotop", 0, "1-1", EXHAUSTED)
    assert client.request(b"XADD", b"zerotop", b"*", b"f", b"v") == EXHAUSTED


def later_xadd(client):
    fill(client, b"later", 3)
    accept(client, b"later", 0, f"{FUTURE}-3")
    # Trimmed IDs, and IDs at or below the retained last-generated ID, are still refused.
    for id_ in ("1-1", f"{FUTURE}-3", f"{FUTURE}-2", f"{FUTURE - 1}-*"):
        assert client.request(b"XADD", b"later", b(id_), b"f", b"v") == SMALLER, id_
    reject(client, b"later", 1, f"{FUTURE}-3", SMALLER)
    # Generated IDs continue from the retained last-generated ID, not from the clock.
    assert client.request(b"XADD", b"later", b"*", b"f", b"v") == bulk(f"{FUTURE}-4")
    assert client.request(b"XADD", b"later", b(f"{FUTURE}-*"), b"f", b"v") == bulk(f"{FUTURE}-5")
    assert client.request(b"XADD", b"later", b"NOMKSTREAM", b"*", b"f", b"v") == bulk(f"{FUTURE}-6")
    accept(client, b"later", 2, f"{FUTURE}-7")
    assert client.request(b"XADD", b"later", b(f"{FUTURE}-8"), b"f", b"v") == bulk(f"{FUTURE}-8")
    assert [i for i, _ in state(client, b"later")[1]] == [f"{FUTURE}-6", f"{FUTURE}-7", f"{FUTURE}-8"]
    # DEL removes the key, after which XADD MAXLEN starts from 0-0 again.
    assert client.request(b"DEL", b"later") == 1
    accept(client, b"later", 0, "0-1")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-xadd-maxlen-") as directory:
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
                    for scenario in (missing, precedence, negative_omitted, order, layout,
                                     composition, zero, later_xadd):
                        scenario(client)
                        print(f"Redis 8.12.0 XADD MAXLEN probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
