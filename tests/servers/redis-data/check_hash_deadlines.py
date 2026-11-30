#!/usr/bin/env python3
"""Probe decoded hash-field deadlines on the pinned Redis listpack profile."""

import json
import time

from check import C1, Client, connect
from check_hash import running_redis


KEY = b"hash"
A = b"\x00\xff"
B = b""
MISSING = b"missing"
MAX_DEADLINE = (2**48 - 1) >> 2
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
SETTERS = (b"HEXPIRE", b"HPEXPIRE", b"HEXPIREAT", b"HPEXPIREAT")
QUERIES = (b"HTTL", b"HPTTL", b"HEXPIRETIME", b"HPEXPIRETIME")


def fields(*names):
    return b"FIELDS", str(len(names)).encode(), *names


def integer(n):
    return str(n).encode()


def millis(reply):
    seconds, micros = (int(bytes(part["bulk"])) for part in reply)
    return seconds * 1000 + micros // 1000


def probe(client):
    count = 0

    def expect(expected, *args):
        nonlocal count
        actual = client.request(*args)
        assert actual == expected, (args, actual, expected)
        count += 1

    def batch(*cases):
        # EXEC gives all enclosed commands one cached snapshot. TIME exposes
        # that snapshot for exact arithmetic checks without a timing tolerance.
        nonlocal count
        expect("OK", b"MULTI")
        expect("QUEUED", b"TIME")
        for args, _ in cases:
            expect("QUEUED", *args)
        result = client.request(b"EXEC")
        assert len(result) == len(cases) + 1, result
        now = millis(result[0])
        for index, (args, expected) in enumerate(cases, 1):
            wanted = expected(now) if callable(expected) else expected
            assert result[index] == wanted, (args, result[index], wanted, now)
            count += 1
        return now

    def wait_until(condition):
        end = time.monotonic() + 5
        while not condition():
            assert time.monotonic() < end, "Timed out waiting for Redis"
            time.sleep(0.01)

    expect("OK", b"DEBUG", b"SET-ACTIVE-EXPIRE", b"0")
    for command in QUERIES + (b"HPERSIST",):
        expect([-2, -2], command, KEY, *fields(A, A))
    for command in SETTERS:
        expect([-2, -2], command, KEY, b"0", *fields(A, A))
    expect("OK", b"SET", KEY, b"wrong")
    for command in QUERIES + (b"HPERSIST",):
        expect(WRONG_TYPE, command, KEY, *fields(A))
    for command in SETTERS:
        expect(WRONG_TYPE, command, KEY, b"0", *fields(A))
    expect(WRONG_TYPE, b"HGET", KEY, A)
    expect({"bulk": list(b"wrong")}, b"GET", KEY)
    expect(1, b"DEL", KEY)

    expect(2, b"HSET", KEY, A, b"value", B, b"")
    expect({"bulk": list(b"listpack")}, b"OBJECT", b"ENCODING", KEY)
    expect([-1, -2, -1], b"HPTTL", KEY, *fields(B, MISSING, B))
    expect([0], b"HPEXPIRE", KEY, b"0", b"XX", *fields(B))
    expect([0], b"HPEXPIRE", KEY, b"999", b"GT", *fields(B))
    batch(
        ((b"HEXPIRE", KEY, b"120", b"NX", *fields(A, MISSING, A)), [1, -2, 0]),
        ((b"HEXPIRETIME", KEY, *fields(A, B, A)), lambda t: [(t + 120999) // 1000, -1, (t + 120999) // 1000]),
        ((b"HPEXPIRE", KEY, b"95001", b"LT", *fields(A, A, B)), [1, 0, 1]),
        ((b"HPEXPIRE", KEY, b"95001", b"GT", *fields(A)), [0]),
        ((b"HEXPIRE", KEY, b"100", b"GT", *fields(A)), [1]),
        ((b"HPTTL", KEY, *fields(A, B, B, MISSING)), [100000, 95001, 95001, -2]),
        ((b"HTTL", KEY, *fields(A, B)), [100, 96]),
        ((b"HPEXPIRETIME", KEY, *fields(A, B)), lambda t: [t + 100000, t + 95001]),
        ((b"HPERSIST", KEY, *fields(A, MISSING, A)), [1, -2, -1]),
        ((b"HEXPIRETIME", KEY, *fields(A)), [-1]),
        ((b"HGET", KEY, B), {"bulk": []}),
    )
    expect({"bulk": list(b"listpackex")}, b"OBJECT", b"ENCODING", KEY)
    expect([1], b"HEXPIREAT", KEY, b"4000000000", *fields(A))
    expect([4000000000000], b"HPEXPIRETIME", KEY, *fields(A))
    expect([1, 1], b"HPEXPIREAT", KEY, integer(MAX_DEADLINE), *fields(A, A))
    expect({"error": "ERR invalid expire time in 'hpexpireat' command"},
           b"HPEXPIREAT", KEY, integer(MAX_DEADLINE + 1), *fields(A))
    expect([MAX_DEADLINE], b"HPEXPIRETIME", KEY, *fields(A))

    # A zero relative duration is equal to the setter's command snapshot.
    expect([2, -2, -2], b"HPEXPIRE", KEY, b"0", *fields(A, MISSING, A))
    expect(1, b"EXISTS", KEY)
    expect([2], b"HEXPIREAT", KEY, b"0", *fields(B))
    expect(0, b"EXISTS", KEY)

    expect(2, b"HSET", KEY, A, b"value", B, b"")
    delta = 150
    now = batch(((b"HPEXPIRE", KEY, integer(delta), *fields(A, B)), [1, 1]))
    wait_until(lambda: millis(client.request(b"TIME")) > now + delta)
    for command in QUERIES + (b"HPERSIST",):
        expect([-2, -2], command, KEY, *fields(A, A))
    # HLEN is a probe of stored entries in this encoding, outside the model.
    expect(2, b"HLEN", KEY)
    expect([0], b"HPEXPIRE", KEY, b"30000", b"NX", *fields(A))
    expect([1], b"HPEXPIRE", KEY, b"30000", b"XX", *fields(A))
    expect({"bulk": list(b"value")}, b"HGET", KEY, A)
    expect(None, b"HGET", KEY, B)
    expect(1, b"HLEN", KEY)
    expect([2], b"HPEXPIRE", KEY, b"0", *fields(A))
    expect(0, b"EXISTS", KEY)

    expect(1, b"HSET", KEY, A, b"value")
    now = batch(((b"HPEXPIRE", KEY, integer(delta), *fields(A)), [1]))
    wait_until(lambda: millis(client.request(b"TIME")) > now + delta)
    expect(1, b"EXISTS", KEY)
    expect(None, b"HGET", KEY, A)
    expect(0, b"EXISTS", KEY)

    # The background sweep is a separate observation outside the Lean steps.
    expect(1, b"HSET", KEY, A, b"value")
    expect([1], b"HPEXPIRE", KEY, integer(delta), *fields(A))
    expect("OK", b"DEBUG", b"SET-ACTIVE-EXPIRE", b"1")
    wait_until(lambda: client.request(b"EXISTS", KEY) == 0)
    expect(0, b"EXISTS", KEY)
    return count


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    config = ("--enable-debug-command", "yes", "--hash-max-template-entries", "0")
    with running_redis(reference, config) as path, connect(path) as connection:
        client = Client(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        count = probe(client)
    print(f"Redis {reference['release']} listpack/listpackex: {count} reply checks passed")


if __name__ == "__main__":
    main()
