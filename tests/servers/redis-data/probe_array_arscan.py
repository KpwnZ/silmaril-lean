#!/usr/bin/env python3
"""Probe ARSCAN key start end [LIMIT count] on the pinned Redis 8.12.0 image.

These checks are empirical and independent of Lean: they never run the Lean model. Each
expected reply comes from a short Python reading of the profile in
`docs/projects/redis-c1/experimental/array-arscan.toml`, over a shadow copy of the array
values this probe wrote itself. A passing run samples the server; it is not a refinement
proof of `src/t_array.c`. Group `parser` records upstream byte decoding and arity, which the
typed model leaves out.
"""

import json
import os
from pathlib import Path
import random
import socket
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


TOP = 2**64 - 2          # largest array index
RESERVED = 2**64 - 1     # UINT64_MAX, refused as an index
SIGNED = 2**63
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
INVALID_INDEX = {"error": "ERR invalid array index"}
NOT_INTEGER = {"error": "ERR value is not an integer or out of range"}
NOT_POSITIVE = {"error": "ERR LIMIT must be positive"}
SYNTAX = {"error": "ERR syntax error"}
ARITY = {"error": "ERR wrong number of arguments for 'arscan' command"}

COUNTS = {}
# A deliberately wrong reading, to show that the probe discriminates (see `mutations` in the
# record). Unset for the real run.
MUTATION = os.environ.get("ARSCAN_PROBE_MUTATION", "")


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


# --- The Python reading of the profile -------------------------------------------------

def convert(value):
    """Index conversion of a canonical decimal: 0..2^64-2, or a negative below -2^63 whose
    magnitude fits 64 bits, taken modulo 2^64. None means 'invalid array index'."""
    if 0 <= value <= (RESERVED if MUTATION == "accept-max" else TOP):
        return value
    if MUTATION == "no-fallback":
        return None
    if -(2**64) < value < -SIGNED:
        return value + 2**64
    return None


def limit_error(count):
    if count < -SIGNED or count >= SIGNED:
        return NOT_INTEGER
    if count <= 0:
        return NOT_POSITIVE
    return None


def index_reply(index):
    # RESP2 sends indices above LLONG_MAX as decimal bulk strings (addReplyUnsignedLongLong).
    return {"bulk": list(str(index).encode())} if index >= SIGNED else index


def expected(shadow, start, stop, limit=None, kind="array"):
    """The reply for canonical integer arguments against one key."""
    first, last = convert(start), convert(stop)
    if first is None or last is None:
        return INVALID_INDEX
    if MUTATION == "lookup-first" and kind not in ("array", "missing"):
        return WRONG_TYPE
    if limit is not None and (error := limit_error(limit)):
        return error
    if kind == "missing":
        return []
    if kind != "array":
        return WRONG_TYPE
    low, high = min(first, last), max(first, last)
    if MUTATION == "exclusive-end":
        high -= 1
    pairs = sorted((i, v) for i, v in shadow.items() if low <= i <= high)
    if first > last and MUTATION != "no-reverse":
        pairs.reverse()
    if MUTATION == "drop-empty":
        pairs = [(i, v) for i, v in pairs if v]
    if limit is not None:
        pairs = pairs[:limit + (1 if MUTATION == "limit-plus-one" else 0)]
    return [[index_reply(i), {"bulk": list(v)}] for i, v in pairs]


# --- Probe plumbing ---------------------------------------------------------------------

class Probe:
    def __init__(self, client):
        self.client = client
        self.shadow = {}

    def count(self, group):
        COUNTS[group] = COUNTS.get(group, 0) + 1

    def arset(self, key, index, *values):
        assert isinstance(self.client.request(b"ARSET", key, b(index), *map(b, values)), int)
        for offset, value in enumerate(values):
            self.shadow.setdefault(key, {})[index + offset] = b(value)

    def ardel(self, key, *indices):
        self.client.request(b"ARDEL", key, *map(b, indices))
        for index in indices:
            self.shadow.get(key, {}).pop(index, None)
        if key in self.shadow and not self.shadow[key]:
            del self.shadow[key]

    def dirty(self):
        info = bytes(self.client.request(b"INFO", b"persistence")["bulk"]).decode()
        return int(next(line.split(":")[1] for line in info.splitlines()
                        if line.startswith("rdb_changes_since_last_save:")))

    def snapshot(self, keys):
        """Observation of keys without ARSCAN: type, count, length, and every shadow slot."""
        out = {b"dbsize": self.client.request(b"DBSIZE")}
        for key in keys:
            kind = self.client.request(b"TYPE", key)
            out[key] = [kind]
            if kind == "array":
                out[key] += [self.client.request(b"ARCOUNT", key),
                             self.client.request(b"ARLEN", key)]
                indices = sorted(self.shadow.get(key, {}))
                if indices:
                    out[key].append(self.client.request(b"ARMGET", key, *map(b, indices)))
            elif kind == "string":
                out[key].append(self.client.request(b"GET", key))
        return out

    def scan(self, group, key, start, stop, limit=None, kind="array"):
        argv = [b"ARSCAN", key, b(start), b(stop)]
        if limit is not None:
            argv += [b"LIMIT", b(limit)]
        got = self.client.request(*argv)
        want = expected(self.shadow.get(key, {}), start, stop, limit, kind)
        assert got == want, (group, argv, got, want)
        self.count(group)
        return got

    def scan_agrees_with_arget(self, group, key, start, stop):
        """Each returned pair is what ARGET reads; for short ranges, the pairs are exactly the
        non-null positions of ARGETRANGE, in its order."""
        got = self.scan(group, key, start, stop)
        for index, value in got:
            index = int(bytes(index["bulk"])) if isinstance(index, dict) else index
            assert self.client.request(b"ARGET", key, b(index)) == value
        first, last = convert(start), convert(stop)
        if abs(first - last) < 4096:
            cells = self.client.request(b"ARGETRANGE", key, b(start), b(stop))
            step = 1 if first <= last else -1
            dense = [[index_reply(first + step * n), cell] for n, cell in enumerate(cells)
                     if cell is not None]
            assert dense == got, (key, start, stop)
            self.count(group + ".argetrange")


def readonly(probe, group, keys, action):
    """Run `action` and check that nothing observable was written."""
    before, dirty = probe.snapshot(keys), probe.dirty()
    action()
    assert probe.snapshot(keys) == before, group
    assert probe.dirty() == dirty, group
    probe.count(group + ".readonly")


# --- Groups -----------------------------------------------------------------------------

def direction(probe):
    """Forward, reversed and singleton ranges, inclusive endpoints, across slice layouts."""
    key = b"layout"
    # A dense slice with holes in its window, a sparse slice, slice boundaries at 4096 and
    # 8192, and indices that need the superdir.
    probe.arset(key, 0, *(f"d{i}" for i in range(40)))
    probe.ardel(key, 3, 4, 17, 39)
    probe.arset(key, 4095, "a", "b", "c")
    probe.arset(key, 8191, "e", "f")
    probe.arset(key, 20000, "s")
    for index in (2**30, 2**40 + 7, SIGNED - 1, SIGNED, SIGNED + 1, TOP - 1, TOP):
        probe.arset(key, index, f"x{index}")
    occupied = sorted(probe.shadow[key])
    points = sorted({0, 1, 2, 3, 4, 5, 38, 39, 40, 4094, 4095, 4096, 4097, 4098, 8190, 8191,
                     8192, 8193, 19999, 20000, 20001, 2**30 - 1, 2**40 + 6, SIGNED - 2,
                     TOP - 2, TOP} | set(occupied))

    def scans():
        for start in points:
            for stop in points:
                probe.scan("direction", key, start, stop)
        for index in occupied + [3, 4, 4096 + 2, 2**30 + 1]:
            probe.scan("direction.singleton", key, index, index)
        for start, stop in ((0, 45), (45, 0), (4090, 4100), (4100, 4090), (8185, 8200),
                            (8200, 8185), (19990, 20010), (20010, 19990), (TOP, TOP - 3000),
                            (TOP - 3000, TOP), (SIGNED - 5, SIGNED + 5)):
            probe.scan_agrees_with_arget("direction.arget", key, start, stop)

    readonly(probe, "direction", [key], scans)
    info = probe.client.request(b"ARINFO", key, b"FULL")
    fields = dict(zip((bytes(k["bulk"]).decode() for k in info[0::2]), info[1::2]))
    layout = {k: v for k, v in fields.items() if isinstance(v, int)}
    print("ARINFO FULL layout of the direction key:", json.dumps(layout), flush=True)


def holes(probe):
    """Holes are skipped; empty bytes are a value; stored bytes come back unchanged."""
    key = b"holes"
    values = ["", "\x00", "1.0", "01", "-0", "1e3", "0.1", "-1.5", "nan", "4611686018427387904",
              "-4611686018427387905", "abcdefg", "abcdefgh", "x" * 200, "\xff\xfe"]
    for position, value in enumerate(values):
        probe.arset(key, 3 * position + 1, value.encode("latin-1"))
    probe.arset(key, 100, b"")
    probe.ardel(key, 4)

    def scans():
        for start, stop in ((0, 200), (200, 0), (0, 0), (1, 1), (2, 3), (4, 4), (100, 100),
                            (99, 101), (101, 99)):
            probe.scan("holes", key, start, stop)
        probe.scan_agrees_with_arget("holes.arget", key, 0, 120)
        probe.scan_agrees_with_arget("holes.arget", key, 120, 0)

    readonly(probe, "holes", [key], scans)
    got = probe.client.request(b"ARSCAN", key, b"100", b"100")
    assert got == [[100, {"bulk": []}]]
    assert probe.client.request(b"ARSCAN", key, b"4", b"4") == []


def limit(probe):
    """LIMIT absent or present: a prefix in traversal order, counted in pairs."""
    key = b"limit"
    probe.arset(key, 2, "a")
    probe.arset(key, 5, "")
    probe.arset(key, 7, "c", "d")
    probe.arset(key, SIGNED, "e")
    probe.arset(key, TOP, "f")
    n = len(probe.shadow[key])

    def scans():
        for start, stop in ((0, TOP), (TOP, 0), (6, 8), (8, 6), (5, 5), (3, 4), (SIGNED, 0)):
            probe.scan("limit", key, start, stop)
            for count in (1, 2, n - 1, n, n + 1, 1000, SIGNED - 1):
                got = probe.scan("limit", key, start, stop, count)
                full = expected(probe.shadow[key], start, stop)
                assert got == full[:count]

    readonly(probe, "limit", [key], scans)


def bounds(probe):
    """Endpoint conversion: the safe maximum, UINT64_MAX, signed values and the unsigned
    fallback for negatives below LLONG_MIN; LIMIT at the long long bounds."""
    key = b"bounds"
    probe.arset(key, 0, "lo")
    probe.arset(key, 1, "one")
    probe.arset(key, 2, "two")
    probe.arset(key, SIGNED - 1, "mid")
    probe.arset(key, SIGNED, "mid1")
    probe.arset(key, TOP, "top")
    endpoints = [0, 1, 2, SIGNED - 1, SIGNED, TOP, RESERVED, 2**64, 2**65, -1, -2, -SIGNED + 1,
                 -SIGNED, -SIGNED - 1, -SIGNED - 2, -(2**64) + 3, -(2**64) + 2, -(2**64) + 1,
                 -(2**64), -(2**64) - 1]
    limits = [None, 1, SIGNED - 1, SIGNED, 2**64, 0, -1, -SIGNED, -SIGNED - 1]

    def scans():
        for start in endpoints:
            for stop in endpoints:
                probe.scan("bounds", key, start, stop)
        for count in limits:
            probe.scan("bounds.limit", key, 0, TOP, count)
            probe.scan("bounds.limit", key, -SIGNED - 1, 0, count)

    readonly(probe, "bounds", [key], scans)
    # UINT64_MAX is refused although ARSEEK accepts it (allow_max is 0 for ARSCAN).
    assert probe.client.request(b"ARSCAN", key, b(RESERVED), b"0") == INVALID_INDEX


def precedence(probe):
    """start, then end, then LIMIT, then WRONGTYPE, then a missing key: on every key kind."""
    probe.arset(b"prec-array", 1, "v")
    assert probe.client.request(b"SET", b"prec-string", b"s") == "OK"
    assert probe.client.request(b"HSET", b"prec-hash", b"f", b"v") == 1
    keys = [(b"prec-missing", "missing"), (b"prec-string", "string"), (b"prec-hash", "hash"),
            (b"prec-array", "array")]
    starts = [0, -1, RESERVED]
    stops = [5, -1, 2**64]
    limits = [None, 1, 0, -1, SIGNED, -SIGNED - 1]

    def scans():
        for key, kind in keys:
            for start in starts:
                for stop in stops:
                    for count in limits:
                        probe.scan("precedence", key, start, stop, count, kind)

    readonly(probe, "precedence", [k for k, _ in keys], scans)
    assert probe.client.request(b"EXISTS", b"prec-missing") == 0


def reply(probe):
    """RESP framing: nested two-element pairs; indices above LLONG_MAX are bulk strings in
    RESP2 and big numbers in RESP3; an empty value is a zero-length bulk string."""
    key = b"reply"
    probe.arset(key, 3, b"")
    probe.arset(key, TOP, b"z")
    path = probe.path
    resp2 = (b"*2\r\n*2\r\n:3\r\n$0\r\n\r\n*2\r\n$20\r\n18446744073709551614\r\n$1\r\nz\r\n")
    resp3 = (b"*2\r\n*2\r\n:3\r\n$0\r\n\r\n*2\r\n(18446744073709551614\r\n$1\r\nz\r\n")
    with connect(path) as raw:
        raw.sendall(b"*4\r\n$6\r\nARSCAN\r\n$5\r\nreply\r\n$1\r\n0\r\n$20\r\n18446744073709551614\r\n")
        assert read_exact(raw, len(resp2)) == resp2
        raw.sendall(b"*2\r\n$5\r\nHELLO\r\n$1\r\n3\r\n")
        drain_hello(raw)
        raw.sendall(b"*4\r\n$6\r\nARSCAN\r\n$5\r\nreply\r\n$1\r\n0\r\n$20\r\n18446744073709551614\r\n")
        assert read_exact(raw, len(resp3)) == resp3
        raw.sendall(b"*4\r\n$6\r\nARSCAN\r\n$7\r\nmissing\r\n$1\r\n0\r\n$1\r\n9\r\n")
        assert read_exact(raw, 4) == b"*0\r\n"
    for _ in range(3):
        probe.count("reply")


def read_exact(connection, size):
    data = b""
    while len(data) < size:
        chunk = connection.recv(size - len(data))
        if not chunk:
            break
        data += chunk
    return data


def drain_hello(connection):
    """Read and discard the RESP3 HELLO map: it ends after the 'modules' entry's array."""
    connection.settimeout(0.5)
    data = b""
    try:
        while True:
            chunk = connection.recv(65536)
            if not chunk:
                break
            data += chunk
    except socket.timeout:
        pass
    connection.settimeout(3)
    assert data.startswith(b"%"), data[:20]


def sampled(probe):
    """Seeded random arrays and ranges against the Python reading."""
    rng = random.Random(812)
    for trial in range(30):
        key = b(f"rand{trial}")
        base = rng.choice([0, 4096 * rng.randrange(1, 50), 2**40, SIGNED - 2000, TOP - 5000])
        for _ in range(rng.randrange(1, 60)):
            index = min(TOP, base + rng.randrange(0, 9000))
            if rng.random() < 0.3:
                run = rng.randrange(2, 30)
                index = min(index, TOP - run)
                probe.arset(key, index, *(rng.choice(["", "v", "12", "1.5", "longer value"])
                                          for _ in range(run)))
            else:
                probe.arset(key, index, rng.choice(["", "w", "-7", "\x00"]))
        for _ in range(rng.randrange(0, 20)):
            probe.ardel(key, rng.choice(sorted(probe.shadow[key])))
            if key not in probe.shadow:
                break
        if key not in probe.shadow:
            continue
        occupied = sorted(probe.shadow[key])

        def point():
            choice = rng.random()
            if choice < 0.5:
                return min(TOP, max(0, rng.choice(occupied) + rng.choice([-1, 0, 0, 1])))
            if choice < 0.9:
                return min(TOP, base + rng.randrange(0, 9500))
            return rng.choice([0, TOP, -SIGNED - 1, -(2**64) + 1])

        def scans():
            for _ in range(60):
                count = rng.choice([None, None, 1, 2, 5, 50])
                probe.scan("sampled", key, point(), point(), count)

        readonly(probe, "sampled", [key], scans)


def parser(probe):
    """Upstream byte decoding, keyword spelling and arity: recorded, not modeled."""
    key = b"parse"
    probe.arset(key, 0, "zero")
    probe.arset(key, 1, "one")
    probe.arset(key, TOP, "top")
    assert probe.client.request(b"SET", b"parse-string", b"s") == "OK"

    def req(*argv):
        probe.count("parser")
        return probe.client.request(*argv)
    one = [[1, {"bulk": list(b"one")}]]
    both = [[0, {"bulk": list(b"zero")}], [1, {"bulk": list(b"one")}]]

    def checks():
        # Endpoints use string2ull with a strtoull fallback: these noncanonical spellings
        # are accepted...
        for token in (b"+1", b"01", b" 1", b"0001"):
            assert req(b"ARSCAN", key, token, token) == one, token
        assert req(b"ARSCAN", key, b"-0", b"1") == both
        assert req(b"ARSCAN", key, b" -18446744073709551614", b"0") == [both[1], both[0]]
        # A leading blank sends a small negative past string2ll to strtoull, which wraps it
        # modulo 2^64: " -2" is the largest index and " -1" is UINT64_MAX, refused.
        assert req(b"ARSCAN", key, b" -2", b"0") == [
            [index_reply(TOP), {"bulk": list(b"top")}], both[1], both[0]]
        assert req(b"ARSCAN", key, b" -1", b"0") == INVALID_INDEX
        assert req(b"ARSCAN", key, b"+-2", b"0") == INVALID_INDEX
        # ...and these are refused.
        for token in (b"1.0", b"", b"0x1", b"1 ", b"abc", b"1e2"):
            assert req(b"ARSCAN", key, token, b"1") == INVALID_INDEX, token
        # LIMIT uses strict long long parsing, after a case-insensitive keyword check.
        for token in (b"+1", b"01", b" 1", b"1.0", b"", b"-0", b"abc"):
            assert req(b"ARSCAN", key, b"0", b"1", b"LIMIT", token) == NOT_INTEGER, token
        for word in (b"limit", b"LiMiT"):
            assert req(b"ARSCAN", key, b"0", b"1", word, b"1") == [both[0]]
        # A sixth argument that is not LIMIT is a syntax error, before its value is read and
        # before the key lookup, but after both endpoints.
        assert req(b"ARSCAN", key, b"0", b"1", b"FOO", b"abc") == SYNTAX
        assert req(b"ARSCAN", b"parse-string", b"0", b"1", b"FOO", b"1") == SYNTAX
        assert req(b"ARSCAN", b"parse-string", b"0", b"1", b"LIMIT", b"x") == NOT_INTEGER
        assert req(b"ARSCAN", key, b"-1", b"1", b"FOO", b"abc") == INVALID_INDEX
        # Five or seven arguments: the handler's arity error, after both endpoints.
        assert req(b"ARSCAN", key, b"0", b"1", b"LIMIT") == ARITY
        assert req(b"ARSCAN", key, b"0", b"1", b"LIMIT", b"1", b"x") == ARITY
        assert req(b"ARSCAN", key, b"-1", b"1", b"LIMIT") == INVALID_INDEX
        assert req(b"ARSCAN", b"parse-string", b"0", b"1", b"LIMIT") == ARITY
        # Fewer than four arguments: the dispatcher's arity error (arity -4).
        assert req(b"ARSCAN", key, b"-1") == ARITY
        assert req(b"ARSCAN", key) == ARITY
        # Command metadata.
        info = req(b"COMMAND", b"INFO", b"arscan")[0]
        assert bytes(info[0]["bulk"]) == b"arscan" and info[1] == -4
        flags = {item if isinstance(item, str) else bytes(item["bulk"]).decode()
                 for item in info[2]}
        assert flags == {"readonly"}, flags

    readonly(probe, "parser", [key, b"parse-string"], checks)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-array-arscan-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as connection:
                client = Client(connection)
                with client.input:
                    server = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone",
                            b"arch_bits:64"} <= set(server)
                    probe = Probe(client)
                    probe.path = path
                    for scenario in (direction, holes, limit, bounds, precedence, reply,
                                     sampled, parser):
                        scenario(probe)
                        print(f"Redis 8.12.0 ARSCAN probe passed: {scenario.__name__}",
                              flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL)
    print("ARSCAN probe counters:", json.dumps(dict(sorted(COUNTS.items()))), flush=True)


if __name__ == "__main__":
    main()
