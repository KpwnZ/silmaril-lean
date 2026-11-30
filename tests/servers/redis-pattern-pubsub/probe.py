#!/usr/bin/env python3
"""Exercise decoded pattern Pub/Sub against a disposable Redis OSS 8.12.0 server."""

import argparse
from contextlib import ExitStack
from pathlib import Path
from runpy import run_path


# Reuse the direct-profile RESP client, including its binary and null decoding.
wire = run_path(str(Path(__file__).resolve().parents[1] / "redis-pubsub" / "probe.py"))
Client, expect, frame = (wire[name] for name in ("Client", "expect", "frame"))

ADMITTED = (
    (b"", b"", True),
    (b"", b"x", False),
    (b"*", b"", False),
    (b"**", b"", False),
    (b"**", b"\x00", True),
    (b"a**", b"a", True),
    (b"**a", b"a", True),
    (b"*a*b", b"zaacb", True),
    (b"*a*b", b"zaac", False),
    (b"?", b"", False),
    (b"?", b"\xff", True),
    (b"?", "é".encode(), False),
    (b"a\x00?", b"a\x00\xff", True),
    (b"a", b"A", False),
    (rb"\*\?\[\\", b"*?[\\", True),
    (b"a]", b"a]", True),
    (b"[z-a]", b"k", True),
    (b"[a-z]", b"\xff", False),
    (b"[a-z]", b"K", False),
    (b"[^a-c]", b"\xff", True),
    (b"[^a-c]", b"b", False),
    (rb"[\]\-]", b"]", True),
    (rb"[\]\-]", b"-", True),
    (b"[\x00\xff]", b"\x00", True),
    (b"[\x00\xff]", b"\xfe", False),
    (b"*a" * 1000, b"a" * 1000, True),
    (b"*a" * 1001, b"a" * 1001, False),
)

# These PSUBSCRIBE arguments succeed in Redis. Their matcher behavior lies
# outside the Lean grammar. High-bit ranges below use Linux amd64 signed char.
OUTSIDE_GRAMMAR = (
    (b"trailing\\", b"trailing\\", True),
    (b"[ab", b"a", True),
    (b"[a\\]", b"]", True),
    (b"[]", b"a", False),
    (b"[^]", b"a", True),
    (b"[-ab]", b"-", True),
    (b"[a-]", b"_", True),
    (b"[a^]", b"^", True),
    (b"[[]", b"[", True),
    (b"[a-\\z]", b"_", True),
    (b"[\x7f-\x81]", b"A", True),
)


def expect_forbidden(client, channel):
    tag, value = client.command(b"PUBLISH", channel, b"rejected")
    expect(tag, b"-")
    if b"only (P|S)SUBSCRIBE" not in value:
        raise AssertionError(f"expected subscribed RESP2 dispatch error, got {value!r}")


def expect_deliveries(client, tag, patterns, channel, payload):
    client.expect(frame(tag, b"message", channel, payload))
    order = []
    for _ in patterns:
        actual_tag, (kind, pattern, actual_channel, actual_payload) = client.read()
        expect((actual_tag, kind, actual_channel, actual_payload), (tag, b"pmessage", channel, payload))
        order.append(pattern)
    expect(set(order), set(patterns))
    return order


def expect_remove_all(client, tag, patterns, direct_count):
    client.send(b"PUNSUBSCRIBE")
    removed = []
    for count in reversed(range(direct_count, direct_count + len(patterns))):
        actual_tag, (kind, pattern, actual_count) = client.read()
        expect((actual_tag, kind, actual_count), (tag, b"punsubscribe", count))
        removed.append(pattern)
    expect(set(removed), set(patterns))


def mixed_probe(host, port):
    with ExitStack() as stack:
        publisher, resp2, resp3, outsider = [Client(host, port, stack) for _ in range(4)]
        info = publisher.command(b"INFO", b"server").splitlines()
        if b"redis_version:8.12.0" not in info or b"redis_mode:standalone" not in info:
            raise AssertionError("expected standalone Redis OSS 8.12.0")
        expect(resp3.command(b"HELLO", b"3")[0], b"%")
        for client, db in zip((publisher, resp2, resp3, outsider), (b"1", b"2", b"3", b"4")):
            expect(client.command(b"SELECT", db), (b"+", b"OK"))

        channel = b"room:k\x00\xff"
        first, second, equivalent = b"room:*", b"room:[z-a]?\xff", b"room:**"
        never = b"other:*"
        expect(resp2.command(b"PUNSUBSCRIBE"), frame(b"*", b"punsubscribe", (b"$", None), 0))
        resp2.send(b"PSUBSCRIBE", first, first, second)
        for pattern, count in ((first, 1), (first, 1), (second, 2)):
            resp2.expect(frame(b"*", b"psubscribe", pattern, count))
        expect_forbidden(resp2, channel)
        expect(resp2.command(b"UNSUBSCRIBE"), frame(b"*", b"unsubscribe", (b"$", None), 2))
        expect(resp2.command(b"SUBSCRIBE", channel), frame(b"*", b"subscribe", channel, 3))

        expect(resp3.command(b"SUBSCRIBE", channel), frame(b">", b"subscribe", channel, 1))
        expect(resp3.command(b"PUNSUBSCRIBE"), frame(b">", b"punsubscribe", (b"_", None), 1))
        resp3.send(b"PSUBSCRIBE", first, second, equivalent)
        for pattern, count in ((first, 2), (second, 3), (equivalent, 4)):
            resp3.expect(frame(b">", b"psubscribe", pattern, count))
        expect(outsider.command(b"PSUBSCRIBE", never), frame(b"*", b"psubscribe", never, 1))

        for actor, payload in ((publisher, b"one\x00\xff"), (resp3, b"")):
            expect(actor.command(b"PUBLISH", channel, payload), 7)
            order2 = expect_deliveries(resp2, b"*", (first, second), channel, payload)
            order3 = expect_deliveries(resp3, b">", (first, second, equivalent), channel, payload)
            expect([pattern for pattern in order3 if pattern != equivalent], order2)
        expect(publisher.command(b"PUBLISH", b"neither", b"no delivery"), 0)
        expect(outsider.command(b"PING"), (b"*", [b"pong", b""]))

        resp2.send(b"PUNSUBSCRIBE", never, first, first)
        for pattern, count in ((never, 3), (first, 2), (first, 2)):
            resp2.expect(frame(b"*", b"punsubscribe", pattern, count))
        expect(resp2.command(b"UNSUBSCRIBE"), frame(b"*", b"unsubscribe", channel, 1))
        expect_forbidden(resp2, channel)
        expect_remove_all(resp2, b"*", (second,), 0)
        expect(resp2.command(b"PING"), (b"+", b"PONG"))

        expect_remove_all(resp3, b">", (first, second, equivalent), 1)
        expect(resp3.command(b"PUBLISH", channel, b"direct only"), 1)
        resp3.expect(frame(b">", b"message", channel, b"direct only"))
        expect(resp3.command(b"UNSUBSCRIBE", channel), frame(b">", b"unsubscribe", channel, 0))
        expect(publisher.command(b"PUBLISH", channel, b"no match"), 0)
        expect(resp2.command(b"PING"), (b"+", b"PONG"))
        expect(resp3.command(b"PING"), (b"+", b"PONG"))
        expect_remove_all(outsider, b"*", (never,), 0)


def matcher_probe(host, port):
    with ExitStack() as stack:
        publisher, subscriber = [Client(host, port, stack) for _ in range(2)]
        for pattern, channel, matched in (*ADMITTED, *OUTSIDE_GRAMMAR):
            try:
                expect(subscriber.command(b"PSUBSCRIBE", pattern), frame(b"*", b"psubscribe", pattern, 1))
                expect(publisher.command(b"PUBLISH", channel, b""), int(matched))
                if matched:
                    subscriber.expect((b"*", [b"pmessage", pattern, channel, b""]))
                expect(subscriber.command(b"PUNSUBSCRIBE", pattern), frame(b"*", b"punsubscribe", pattern, 0))
            except (AssertionError, ValueError) as error:
                raise AssertionError(f"matcher fixture {pattern!r} on {channel!r}: {error}") from error


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=16388)
    args = parser.parse_args()
    mixed_probe(args.host, args.port)
    matcher_probe(args.host, args.port)
    print(f"Redis 8.12.0 pattern Pub/Sub passed (mixed RESP2/3 and {len(ADMITTED) + len(OUTSIDE_GRAMMAR)} matcher fixtures).")
