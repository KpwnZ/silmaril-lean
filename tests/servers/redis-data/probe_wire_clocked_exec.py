#!/usr/bin/env python3
"""Probe clean EXEC on the Redis C1 pinned image using RESP2 and no Lean oracle.

Run with python3 -B tests/servers/redis-data/probe_wire_clocked_exec.py.
Each instance uses an isolated Unix socket, one DB, and no persistence. Docker
start and cleanup, socket readiness and I/O, and the active-expiry poll are bounded.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from check import C1, Client, connect


LONG_TTL = 600_000
SAFE_ROUND_MS = 2**63 - 1 - 500
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}


def decimal(value):
    return str(value).encode("ascii")


def bulk(value):
    return {"bulk": list(value)}


def expect(client, expected, *argv):
    actual = client.request(*argv)
    assert actual == expected, (argv, expected, actual)


def queue(client, commands):
    for argv in commands:
        expect(client, "QUEUED", *argv)


def clean_fifo(client):
    # Redis rounds nonnegative remaining or absolute ms as (ms + 500) / 1000.
    # The signed addition is representable through INT64_MAX - 500.
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L882-L904
    cases = [
        ((b"SET", b"k", b"v"), "OK"),
        ((b"PEXPIRE", b"k", b"499"), 1),
        ((b"PTTL", b"k"), 499),
        ((b"TTL", b"k"), 0),
        ((b"PEXPIRE", b"k", b"500"), 1),
        ((b"TTL", b"k"), 1),
        ((b"PEXPIRE", b"k", b"500", b"XX", b"GT"), 0),
        ((b"APPEND", b"k", b"!"), 2),
        ((b"LPOP", b"k"), WRONG_TYPE),
        ((b"PTTL", b"k"), 500),
        ((b"GET", b"k"), bulk(b"v!")),
        ((b"PEXPIREAT", b"k", decimal(SAFE_ROUND_MS)), 1),
        ((b"PEXPIRETIME", b"k"), SAFE_ROUND_MS),
        ((b"EXPIRETIME", b"k"), (SAFE_ROUND_MS + 500) // 1000),
        ((b"SET", b"k", b"v!"), "OK"),
        ((b"PTTL", b"k"), -1),
        # A zero relative TTL sets when == snapshot and deletes immediately.
        # Passive and active equality are source and Lean cases, not timed here.
        # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L668-L676
        ((b"PEXPIRE", b"k", b"0"), 1),
        ((b"PTTL", b"k"), -2),
        ((b"ZMSCORE", b"k", b"one", b"two"), [None, None]),
    ]
    expect(client, "OK", b"MULTI")
    queue(client, (argv for argv, _ in cases))
    expect(client, [reply for _, reply in cases], b"EXEC")
    expect(client, None, b"GET", b"k")
    print(f"Clean EXEC: {len(cases)} FIFO slots matched, including nested nulls and an error")


def queue_boundary(client, observer):
    # Arity is checked on dispatch. The setter parses the number inside its handler.
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4820-L4829
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L742-L774
    expect(client, "OK", b"MULTI")
    queue(client, [
        (b"PEXPIRE", b"late-key", decimal(LONG_TTL)),
        (b"PEXPIRE", b"late-key", b"bad"),
        (b"GET", b"late-key"),
        (b"PTTL", b"late-key"),
    ])
    expect(observer, None, b"GET", b"late-key")
    expect(observer, "OK", b"SET", b"late-key", b"intervening")
    expect(client, [1, {"error": "ERR value is not an integer or out of range"},
                    bulk(b"intervening"), LONG_TTL], b"EXEC")

    # Excluded dirty-queue control. A later QUEUED ack does not undo the rejection.
    expect(client, "OK", b"MULTI")
    queue(client, [(b"SET", b"aborted", b"first")])
    expect(client, {"error": "ERR wrong number of arguments for 'get' command"}, b"GET")
    queue(client, [(b"SET", b"aborted", b"last")])
    expect(client, {"error": "EXECABORT Transaction discarded because of previous errors."}, b"EXEC")
    expect(client, None, b"GET", b"aborted")
    print("Queue boundary: intervening write visible, numeric error in its slot, wrong arity aborts")


def time_ms(reply):
    seconds, micros = (int(bytes(part["bulk"])) for part in reply)
    return seconds * 1000 + micros // 1000


def clock_control(client, observer):
    # TIME and DEBUG SLEEP are test controls. The first TIME slot reads the
    # cached wall time at EXEC entry. Nested call() keeps the outer snapshot.
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1462
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5615-L5619
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L185-L231
    for key in (b"early", b"late", b"short", b"untouched"):
        expect(client, "OK", b"SET", key, b"v")
    expect(client, 4, b"DBSIZE")
    before_multi = time_ms(client.request(b"TIME"))
    expect(client, "OK", b"MULTI")
    time.sleep(0.25)
    queue(client, [
        (b"TIME",),
        (b"PEXPIRE", b"early", decimal(LONG_TTL)),
        (b"PEXPIRETIME", b"early"),
        (b"PEXPIRE", b"short", b"500"),
        (b"PEXPIRE", b"untouched", b"500"),
        (b"DEBUG", b"SLEEP", b"1"),
        (b"PEXPIRE", b"late", decimal(LONG_TTL)),
        (b"PEXPIRETIME", b"late"),
        (b"GET", b"short"),
        (b"PTTL", b"short"),
    ])
    after_queue = time_ms(observer.request(b"TIME"))
    time.sleep(0.25)
    started = time.monotonic()
    reply = client.request(b"EXEC")
    elapsed_ms = int((time.monotonic() - started) * 1000)
    after_exec = time_ms(client.request(b"TIME"))
    assert isinstance(reply, list) and len(reply) == 10, reply
    snapshot = time_ms(reply[0])
    deadline = snapshot + LONG_TTL
    expected = [reply[0], 1, deadline, 1, 1, "OK", 1, deadline, bulk(b"v"), 500]
    assert reply == expected, (expected, reply)
    # Lower bounds separate phases with slack. Socket timeouts bound waiting.
    assert after_queue - before_multi >= 200, (before_multi, after_queue)
    assert snapshot - after_queue >= 200, (after_queue, snapshot)
    assert elapsed_ms >= 900 and after_exec - snapshot >= 900, (elapsed_ms, snapshot, after_exec)
    print(f"Delayed EXEC: {elapsed_ms} ms elapsed, snapshot {snapshot} ms "
          f"({snapshot - before_multi} ms after pre-MULTI, {snapshot - after_queue} ms after queue), "
          f"both deadlines {deadline} ms, short PTTL 500")

    # DBSIZE and INFO do not look up either expired key. No client accesses
    # 'untouched' after the setter, or either short-lived key after EXEC.
    # This bounded poll establishes an observation, not an expiry latency guarantee.
    # https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L29-L54
    for _ in range(100):
        size = client.request(b"DBSIZE")
        if size == 2:
            break
        time.sleep(0.02)
    else:
        raise AssertionError(f"DBSIZE did not fall from 4 to 2 within the poll: {size}")
    stats = bytes(client.request(b"INFO", b"stats")["bulk"]).splitlines()
    assert b"expired_keys_active:2" in stats, stats
    print("Active expiry: DBSIZE 4 to 2, expired_keys_active 2")

    expect(client, 1, b"PEXPIRE", b"early", decimal(LONG_TTL))
    early = client.request(b"PEXPIRETIME", b"early")
    expect(client, "OK", b"DEBUG", b"SLEEP", b"1")
    expect(client, 1, b"PEXPIRE", b"late", decimal(LONG_TTL))
    late = client.request(b"PEXPIRETIME", b"late")
    assert late - early >= 900, (early, late)
    print(f"Standalone delay control: deadline difference {late - early} ms")


def run_probe(reference, debug, probe):
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-clocked-exec-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--dir", "/probe", "--databases", "1", "--save", "", "--appendonly", "no",
            "--enable-debug-command", debug,
        ], text=True, timeout=90).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as connection, connect(path) as peer:
                client, observer = Client(connection), Client(peer)
                with client.input, observer.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone",
                            b"arch_bits:64"} <= set(info), info
                    probe(client, observer)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL, timeout=10)


def ordinary(client, observer):
    clean_fifo(client)
    queue_boundary(client, observer)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    assert reference["runtime"]["platform"] == "linux/amd64"
    run_probe(reference, "no", ordinary)
    run_probe(reference, "local", clock_control)


if __name__ == "__main__":
    main()
