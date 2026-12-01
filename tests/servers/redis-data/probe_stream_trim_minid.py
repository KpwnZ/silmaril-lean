#!/usr/bin/env python3
"""Probe exact XTRIM MINID on the pinned Redis image, independently of Lean.

These checks are empirical. They do not run the Lean model. Streams have no consumer
groups, and every XTRIM uses the default or explicit KEEPREF policy, with no `~` or LIMIT.
The `parser` group records how Redis decodes ID tokens; the Lean model starts from a typed
cutoff and does not decode bytes.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


FUTURE = 99999999999999
MAX = 2**64 - 1
MAX_ID = f"{MAX}-{MAX}"
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
INVALID = {"error": "ERR Invalid stream ID specified as stream command argument"}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}
EXHAUSTED = {"error": "ERR The stream has exhausted the last possible ID, unable to add more items"}


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


def bulk(text):
    return {"bulk": list(b(text))}


def text(reply):
    return bytes(reply["bulk"]).decode()


def parse(id_):
    ms, seq = id_.split("-")
    return int(ms), int(seq)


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


def xtrim(client, key, cutoff, *spelling):
    """`spelling` is `()`, `("=",)`, or either with KEEPREF placed before MINID only."""
    if spelling and spelling[0] == "KEEPREF-first":
        argv = [b"KEEPREF", b"MINID", *map(b, spelling[1:]), b(cutoff)]
    else:
        argv = [b"MINID", *map(b, spelling), b(cutoff)]
    return client.request(b"XTRIM", key, *argv)


def below(live, cutoff):
    """The model: the live prefix strictly below the cutoff goes."""
    bound = parse(cutoff)
    return [id_ for id_ in live if parse(id_) >= bound]


def expect(client, key, cutoff, reply, after=None, *spelling):
    """Check reply, the observable state after, and that dirty moves by the count."""
    before, prior = dirty(client), state(client, key)
    assert (got := xtrim(client, key, cutoff, *spelling)) == reply, (key, cutoff, spelling, got)
    if isinstance(reply, int) and reply > 0:
        kind, ids, last = prior
        assert state(client, key) == (kind, after, last), (key, cutoff, spelling)
        assert dirty(client) == before + reply, (key, cutoff)
    else:
        assert state(client, key) == prior, (key, cutoff, spelling)
        assert dirty(client) == before, (key, cutoff, spelling)


def trim(client, key, cutoff, *spelling):
    """Trim a stream and check the result against the model."""
    _, live, _ = state(client, key)
    after = below(live, cutoff)
    expect(client, key, cutoff, len(live) - len(after), after, *spelling)
    return after


def fill(client, key, ids):
    for id_ in ids:
        assert client.request(b"XADD", key, b(id_), b"f", b"v") == bulk(id_)
    return list(ids)


SPELLINGS = [(), ("=",), ("KEEPREF-first",), ("KEEPREF-first", "=")]
STANDARD = ["1-1", "1-2", "1-3", "2-0", "2-5", "3-0"]


def missing(client):
    for spelling in SPELLINGS:
        for cutoff in ("0-0", "0", "5", MAX_ID):
            expect(client, b"absent", cutoff, 0, None, *spelling)
    assert client.request(b"EXISTS", b"absent") == 0


def wrong_type(client):
    assert client.request(b"SET", b"str", b"{") == "OK"
    for spelling in SPELLINGS:
        for cutoff in ("0-0", MAX_ID):
            expect(client, b"str", cutoff, WRONG_TYPE, None, *spelling)
        # The ID is parsed before the key lookup, so a malformed token wins over WRONGTYPE.
        expect(client, b"str", "+", INVALID, None, *spelling)
    expect(client, b"absent", "*", INVALID)
    assert client.request(b"GET", b"str") == bulk("{")


def parser(client):
    """Redis's decoding of MINID tokens. Byte syntax is outside the Lean model."""
    ids = fill(client, b"parse", STANDARD)
    rejected = ["-", "+", "*", "5-*", "", "-1", "-5", "5-", "5-1-1", "x", "1.5",
                str(MAX + 1), f"5-{MAX + 1}", "0" * 127 + "5", "~"]
    for token in rejected:
        for spelling in ((), ("=",)):
            expect(client, b"parse", token, INVALID, None, *spelling)
            expect(client, b"absent", token, INVALID, None, *spelling)
    # Accepted tokens and the typed cutoff each decodes to, as `streamGenericParseIDOrReply`
    # with missing_seq 0 and strtoull's leniency give them.
    accepted = {"0": "0-0", "2": "2-0", "1-2": "1-2", "002": "2-0", "+2": "2-0", " 2": "2-0",
                "2-+5": "2-5", "0" * 126 + "2": "2-0", str(MAX): f"{MAX}-0", MAX_ID: MAX_ID}
    for token, decoded in accepted.items():
        for index, spelling in enumerate(((), ("=",))):
            key = b(f"parse:{token}:{index}")
            fill(client, key, STANDARD)
            after = below(ids, decoded)
            expect(client, key, token, len(ids) - len(after), after, *spelling)


def noop(client):
    ids = fill(client, b"noop", STANDARD)
    for spelling in SPELLINGS:
        for cutoff in ("0-0", "0", "1", "1-0", "1-1"):
            expect(client, b"noop", cutoff, 0, None, *spelling)
    assert state(client, b"noop") == ("stream", ids, ids[-1])


def threshold(client):
    for index, spelling in enumerate(SPELLINGS):
        key = b(f"threshold{index}")
        live = fill(client, key, STANDARD)
        # The entry equal to the cutoff stays; 1-(2^64-1) sorts below 2-0.
        for cutoff in ("1-2", "1-2", f"1-{MAX}", "2-5", "2-6"):
            live = trim(client, key, cutoff, *spelling)
        assert live == ["3-0"]


def tombstones(client):
    for index, spelling in enumerate(SPELLINGS):
        key = b(f"tomb{index}")
        ids = fill(client, key, STANDARD)
        # Tombstones at the cutoff, inside the removed prefix and at the stream's end.
        assert client.request(b"XDEL", key, b"1-2", b"2-0", b"3-0") == 3
        assert state(client, key) == ("stream", ["1-1", "1-3", "2-5"], "3-0")
        expect(client, key, "1-2", 1, ["1-3", "2-5"], *spelling)
        expect(client, key, "2-0", 1, ["2-5"], *spelling)
        expect(client, key, "2-0", 0, None, *spelling)
        expect(client, key, "3-0", 1, [], *spelling)


def layout(client):
    """The same logical trims on different node sizes give the same observations."""
    observed = []
    for size in (1, 2, 7, 100):
        assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b(size)) == "OK"
        key = b(f"layout{size}")
        ids = fill(client, key, [f"{ms}-{seq}" for ms in range(1, 51) for seq in range(5)])
        gone = {ids[10], ids[11], ids[13], ids[200], ids[249]}
        assert client.request(b"XDEL", key, *map(b, sorted(gone))) == len(gone)
        steps = []
        for cutoff in ("3-0", ids[11], ids[13], "3-3", "20-0", ids[200], "41-0", "50-4",
                       "50-5", MAX_ID):
            steps.append((cutoff, trim(client, key, cutoff), state(client, key)[2]))
        observed.append(steps)
    assert client.request(b"CONFIG", b"SET", b"stream-node-max-entries", b"100") == "OK"
    assert all(steps == observed[0] for steps in observed)


def full(client):
    ids = fill(client, b"full", [f"{FUTURE}-{seq}" for seq in range(1, 5)])
    expect(client, b"full", f"{FUTURE + 1}-0", 4, [])
    assert client.request(b"EXISTS", b"full") == 1
    assert client.request(b"TYPE", b"full") == "stream"
    assert client.request(b"XLEN", b"full") == 0
    assert client.request(b"GET", b"full") == WRONG_TYPE
    assert state(client, b"full") == ("stream", [], ids[-1])
    expect(client, b"full", MAX_ID, 0)
    # An entry at the maximum ID survives the maximum cutoff.
    fill(client, b"top", ["1-1", MAX_ID])
    expect(client, b"top", MAX_ID, 1, [MAX_ID])
    assert client.request(b"XADD", b"top", b"*", b"f", b"v") == EXHAUSTED
    assert state(client, b"top") == ("stream", [MAX_ID], MAX_ID)


def later_xadd(client):
    ms, cut = FUTURE, FUTURE + 100
    fill(client, b"later", [f"{ms}-1", f"{ms}-2", f"{ms + 4}-0"])
    assert client.request(b"XDEL", b"later", b(f"{ms + 4}-0")) == 1
    # The cutoff is above the last-generated ID, which it does not raise.
    assert xtrim(client, b"later", f"{cut}-0") == 2
    assert state(client, b"later") == ("stream", [], f"{ms + 4}-0")
    for id_ in (f"{ms}-2", f"{ms + 4}-0", f"{ms + 3}-*"):
        assert client.request(b"XADD", b"later", b(id_), b"f", b"v") == SMALLER, id_
    # Generated IDs continue from the last-generated ID, not from the clock or the cutoff.
    assert client.request(b"XADD", b"later", b(f"{ms + 4}-*"), b"f", b"v") == bulk(f"{ms + 4}-1")
    assert client.request(b"XADD", b"later", b"*", b"f", b"v") == bulk(f"{ms + 4}-2")
    assert client.request(b"XADD", b"later", b"NOMKSTREAM", b"*", b"f", b"v") == bulk(f"{ms + 4}-3")
    # An explicit ID below the earlier cutoff is still accepted.
    assert client.request(b"XADD", b"later", b(f"{ms + 10}-0"), b"f", b"v") == bulk(f"{ms + 10}-0")
    live = [f"{ms + 4}-1", f"{ms + 4}-2", f"{ms + 4}-3", f"{ms + 10}-0"]
    assert state(client, b"later") == ("stream", live, f"{ms + 10}-0")
    assert xtrim(client, b"later", f"{ms + 10}-0") == 3
    assert state(client, b"later") == ("stream", [f"{ms + 10}-0"], f"{ms + 10}-0")
    # DEL removes the drained key, after which XADD starts from 0-0 again.
    assert xtrim(client, b"later", MAX_ID) == 1
    assert client.request(b"DEL", b"later") == 1
    assert client.request(b"XADD", b"later", b"0-*", b"f", b"v") == bulk("0-1")


def schedule(client):
    """The timed schedule of the Lean checks, with explicit IDs in place of the clock."""
    replies = [client.request(b"XADD", b"sched", b(id_), b"f", b"v") for id_ in ("5-0", "5-1", "5-2")]
    replies += [xtrim(client, b"sched", "5-1"), client.request(b"XLEN", b"sched"),
                xtrim(client, b"sched", "5-1"), client.request(b"XDEL", b"sched", b"5-1"),
                client.request(b"XTRIM", b"sched", b"MAXLEN", b"0"),
                client.request(b"XADD", b"sched", b"5-*", b"f", b"v"),
                xtrim(client, b"sched", MAX_ID)]
    assert replies == [bulk("5-0"), bulk("5-1"), bulk("5-2"), 1, 2, 0, 1, 1, bulk("5-3"), 1], replies
    assert state(client, b"sched") == ("stream", [], "5-3")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-trim-minid-") as directory:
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
                    for scenario in (missing, wrong_type, parser, noop, threshold, tombstones,
                                     layout, full, later_xadd, schedule):
                        scenario(client)
                        print(f"Redis 8.12.0 XTRIM MINID probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
