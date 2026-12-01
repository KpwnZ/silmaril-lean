#!/usr/bin/env python3
"""Probe explicit-ID XADD with exact MINID on the pinned Redis image, independently of Lean.

These checks are empirical. They do not run the Lean model. Streams have no consumer groups.
Every XADD uses a fully explicit `<ms>-<seq>` ID, an exact MINID (implicit or `=`), and the
default or explicit KEEPREF policy, with no NOMKSTREAM, MAXLEN, `~`, LIMIT or IDMP. Group
`parser` records upstream byte decoding of the cutoff token, which the typed model leaves out.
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
INVALID = {"error": "ERR Invalid stream ID specified as stream command argument"}
ZERO = {"error": "ERR The ID specified in XADD must be greater than 0-0"}
EXHAUSTED = {"error": "ERR The stream has exhausted the last possible ID, unable to add more items"}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


def bulk(text):
    return {"bulk": list(b(text))}


def text(reply):
    return bytes(reply["bulk"]).decode()


def parse(id_):
    ms, seq = id_.split("-")
    return int(ms), int(seq)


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


def xadd(client, key, cutoff, id_, fields=(b"f", b"v"), spelling=()):
    """`spelling` is `()`, `("=",)`, or either with KEEPREF placed before MINID only."""
    if spelling and spelling[0] == "KEEPREF-first":
        argv = [b"KEEPREF", b"MINID", *map(b, spelling[1:]), b(cutoff)]
    else:
        argv = [b"MINID", *map(b, spelling), b(cutoff)]
    return client.request(b"XADD", key, *argv, b(id_), *fields)


def model(prior, cutoff, id_, fields=(b"f", b"v")):
    """The state the model predicts after a successful append-then-trim."""
    _, entries, _ = prior if prior[0] == "stream" else ("stream", [], "0-0")
    entries = entries + [(id_, list(fields))]
    kept = [entry for entry in entries if parse(entry[0]) >= parse(cutoff)]
    return "stream", kept, id_


def accept(client, key, cutoff, id_, fields=(b"f", b"v"), spelling=()):
    prior = state(client, key)
    assert (got := xadd(client, key, cutoff, id_, fields, spelling)) == bulk(id_), (key, got)
    assert state(client, key) == model(prior, cutoff, id_, fields), (key, cutoff, id_)


def reject(client, key, cutoff, id_, error, spelling=()):
    prior = state(client, key)
    assert (got := xadd(client, key, cutoff, id_, spelling=spelling)) == error, (key, id_, got)
    assert state(client, key) == prior, (key, cutoff, id_)


def fill(client, key, count, ms=1):
    ids = [f"{ms}-{seq}" for seq in range(1, count + 1)]
    for id_ in ids:
        assert client.request(b"XADD", key, b(id_), b"f", b"v") == bulk(id_)
    return ids


def missing(client):
    """A missing key is created, even when a cutoff above the new ID removes it at once."""
    for index, spelling in enumerate(SPELLINGS):
        for cutoff in ("0-0", "5-2", "5-3", "5-4", f"{MAX}-{MAX}"):
            key = b(f"absent{index}-{cutoff}")
            accept(client, key, cutoff, "5-3", spelling=spelling)
            assert client.request(b"EXISTS", key) == 1
    assert state(client, b"absent0-5-3") == ("stream", [("5-3", [b"f", b"v"])], "5-3")
    assert state(client, b"absent0-5-4") == ("stream", [], "5-3")


def precedence(client):
    """0-0, then WRONGTYPE, then exhausted, then not increasing, whatever the typed cutoff."""
    assert client.request(b"SET", b"str", b"{") == "OK"
    top = f"{MAX}-{MAX}"
    for spelling in SPELLINGS:
        for cutoff in ("0-0", "1-0", top):
            reject(client, b"str", cutoff, "0-0", ZERO, spelling)
            reject(client, b"str", cutoff, "1-0", WRONG_TYPE, spelling)
            reject(client, b"nothing", cutoff, "0-0", ZERO, spelling)
    assert client.request(b"EXISTS", b"nothing") == 0
    assert client.request(b"GET", b"str") == bulk("{")
    assert client.request(b"XADD", b"top", b(top), b"f", b"v") == bulk(top)
    ids = fill(client, b"stale", 6)
    assert client.request(b"XDEL", b"stale", b(ids[4]), b(ids[5])) == 2
    for spelling in SPELLINGS:
        for cutoff in ("0-0", "1-3", top):
            reject(client, b"top", cutoff, "0-0", ZERO, spelling)
            reject(client, b"top", cutoff, "1-1", EXHAUSTED, spelling)
            reject(client, b"top", cutoff, top, EXHAUSTED, spelling)
            for id_ in (ids[5], ids[4], ids[0], "1-0"):
                reject(client, b"stale", cutoff, id_, SMALLER, spelling)
    assert state(client, b"stale") == ("stream", [(i, [b"f", b"v"]) for i in ids[:4]], ids[5])


def parser(client):
    """Upstream byte decoding of the cutoff token: recorded, not modeled.

    A malformed cutoff fails in the option loop, before the entry ID is parsed, before the 0-0
    check and before the key lookup. An abbreviated `<ms>` cutoff decodes as `<ms>-0`."""
    assert client.request(b"SET", b"pstr", b"{") == "OK"
    for token in ("-", "+", "*", "5-*", "abc", "-1", "5-1-1", str(2**64)):
        for spelling in ((), ("=",)):
            for key in (b"pstr", b"pnothing"):
                for id_ in ("0-0", "1-0", "bogus"):
                    assert xadd(client, key, token, id_, spelling=spelling) == INVALID, token
    assert client.request(b"EXISTS", b"pnothing") == 0
    for key in (b"pshort", b"plong"):
        ids = fill(client, key, 3, ms=5)
        assert client.request(b"XADD", key, b"1-1", b"f", b"v") == SMALLER
        assert ids
    assert xadd(client, b"pshort", "5", "6-0") == bulk("6-0")
    assert xadd(client, b"plong", "5-0", "6-0") == bulk("6-0")
    assert state(client, b"pshort") == state(client, b"plong")


def threshold(client):
    """Equal IDs stay; the new entry stays at a cutoff equal to it; tombstones do not count."""
    for index, spelling in enumerate(SPELLINGS):
        key = b(f"threshold{index}")
        ids = fill(client, key, 6)
        # A tombstone in the middle and a retained last-generated ID above the live ones.
        assert client.request(b"XDEL", key, b(ids[2]), b(ids[5])) == 2
        accept(client, key, "1-0", "2-0", spelling=spelling)
        accept(client, key, ids[1], "2-1", (b"f", b"v", b"f", b"w", b"\x00", b""), spelling)
        accept(client, key, ids[2], "2-2", spelling=spelling)
        accept(client, key, "2-1", "3-0", spelling=spelling)
        accept(client, key, "3-0", "3-1", spelling=spelling)
        accept(client, key, "3-1", "4-0", spelling=spelling)
        # A cutoff equal to the new ID keeps exactly the new entry.
        accept(client, key, "4-1", "4-1", spelling=spelling)
        assert state(client, key) == ("stream", [("4-1", [b"f", b"v"])], "4-1")


def layout(client):
    """The same logical appends on different node sizes give the same observations."""
    observed = []
    for size in (1, 2, 7, 100):
        assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b(size)) == "OK"
        key = b(f"layout{size}")
        ids = fill(client, key, 250)
        assert client.request(b"XDEL", key, b(ids[10]), b(ids[200])) == 2
        steps = []
        cutoffs = ("0-0", "1-1", ids[10], ids[11], "1-120", ids[200], "1-250", "2-3", "2-9", "2-12")
        for seq, cutoff in enumerate(cutoffs, start=1):
            accept(client, key, cutoff, f"2-{seq}")
            steps.append(state(client, key))
        observed.append(steps)
    assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b"100") == "OK"
    assert all(steps == observed[0] for steps in observed)


def composition(client):
    """One XADD MINID gives the state of XADD then XTRIM MINID, and of XADD MAXLEN with the
    kept count, on twin keys."""
    cutoffs = ("0-0", "1-1", "1-2", "1-3", "1-5", "1-6", "7-6", "7-7", "7-8", f"{MAX}-{MAX}")
    for cutoff in cutoffs:
        one, two, three = b(f"one{cutoff}"), b(f"two{cutoff}"), b(f"three{cutoff}")
        for key in (one, two, three):
            ids = fill(client, key, 5)
            assert client.request(b"XDEL", key, b(ids[1])) == 1
        prior = state(client, one)
        assert xadd(client, one, cutoff, "7-7") == bulk("7-7")
        assert client.request(b"XADD", two, b"7-7", b"f", b"v") == bulk("7-7")
        removed = client.request(b"XTRIM", two, b"MINID", b(cutoff))
        kept = len(model(prior, cutoff, "7-7")[1])
        assert removed == 5 - kept, (cutoff, removed)
        assert client.request(b"XADD", three, b"MAXLEN", b(kept), b"7-7", b"f", b"v") == bulk("7-7")
        assert state(client, one) == state(client, two) == state(client, three), cutoff


def above(client):
    """A cutoff above the new ID: empty stream kept, appended ID replied and retained."""
    fill(client, b"later", 3)
    accept(client, b"later", f"{FUTURE + 1}-0", f"{FUTURE}-3")
    assert client.request(b"EXISTS", b"later") == 1
    assert client.request(b"TYPE", b"later") == "stream"
    assert state(client, b"later") == ("stream", [], f"{FUTURE}-3")
    # Trimmed IDs, and IDs at or below the retained last-generated ID, are still refused.
    for id_ in ("1-1", f"{FUTURE}-3", f"{FUTURE}-2", f"{FUTURE - 1}-*"):
        assert client.request(b"XADD", b"later", b(id_), b"f", b"v") == SMALLER, id_
    reject(client, b"later", "0-0", f"{FUTURE}-3", SMALLER)
    reject(client, b"later", f"{FUTURE + 1}-0", f"{FUTURE}-3", SMALLER)
    assert client.request(b"XADD", b"later", b"MAXLEN", b"5", b(f"{FUTURE}-3"), b"f", b"v") == SMALLER
    # An ID below the earlier cutoff but above the appended ID is accepted.
    assert client.request(b"XADD", b"later", b(f"{FUTURE}-4"), b"f", b"v") == bulk(f"{FUTURE}-4")
    # Generated IDs continue from the retained last-generated ID, not from the clock.
    assert client.request(b"XADD", b"later", b"*", b"f", b"v") == bulk(f"{FUTURE}-5")
    assert client.request(b"XADD", b"later", b(f"{FUTURE}-*"), b"f", b"v") == bulk(f"{FUTURE}-6")
    accept(client, b"later", f"{FUTURE}-6", f"{FUTURE}-7")
    assert [i for i, _ in state(client, b"later")[1]] == [f"{FUTURE}-6", f"{FUTURE}-7"]
    # DEL removes the key, after which XADD MINID starts from 0-0 again.
    assert client.request(b"DEL", b"later") == 1
    accept(client, b"later", f"{MAX}-{MAX}", "0-1")
    # The maximum ID at the maximum cutoff is kept, then nothing more can be appended.
    accept(client, b"top2", f"{MAX}-{MAX}", f"{MAX}-{MAX}")
    assert state(client, b"top2") == ("stream", [(f"{MAX}-{MAX}", [b"f", b"v"])], f"{MAX}-{MAX}")
    reject(client, b"top2", "0-0", "1-1", EXHAUSTED)
    assert client.request(b"XADD", b"top2", b"*", b"f", b"v") == EXHAUSTED


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-xadd-minid-") as directory:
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
                    for scenario in (missing, precedence, parser, threshold, layout,
                                     composition, above):
                        scenario(client)
                        print(f"Redis 8.12.0 XADD MINID probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
