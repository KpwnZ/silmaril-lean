#!/usr/bin/env python3
"""Check pinned Redis SELECT and clean EXEC. Writes ordered JSONL evidence to stdout."""

from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from check import C1, Client, connect
from probe_wire_clocked_exec import bulk, time_ms


class RecordedInput:
    def __init__(self, stream):
        self.stream = stream
        self.raw = bytearray()

    def read(self, size):
        data = self.stream.read(size)
        self.raw.extend(data)
        return data

    def readline(self):
        data = self.stream.readline()
        self.raw.extend(data)
        return data


def emit(**fields):
    print(json.dumps(fields), flush=True)


def request(client, *words):
    client.input.raw.clear()
    reply = client.request(*(word.encode("ascii") for word in words))
    emit(client=client.name, argv=words, raw_resp2=client.input.raw.decode("ascii"))
    return reply


def expect(client, expected, *words):
    actual = request(client, *words)
    assert actual == expected, (client.name, words, expected, actual)


BAD_INTEGER = {"error": "ERR value is not an integer or out of range"}
OUT_OF_RANGE = {"error": "ERR DB index is out of range"}
INT32_OVERFLOW = {"error": "ERR value is out of range, value must between -2147483648 and 2147483647"}


def db_of(client, observer=None):
    if observer is None:
        reply = request(client, "CLIENT", "INFO")
    else:
        reply = request(observer, "CLIENT", "LIST", "ID", str(client.id))
    fields = bytes(reply["bulk"]).split()
    return int(next(field[3:] for field in fields if field.startswith(b"db=")))


def session(a, b, c):
    emit(scenario="standalone selections and independent retained deadlines")
    for client in (a, b, c):
        client.id = request(client, "CLIENT", "ID")
        assert db_of(client) == 0
    expect(a, [bulk(b"databases"), bulk(b"16")], "CONFIG", "GET", "databases")
    expect(a, "OK", "SET", "k", "zero")
    expect(b, bulk(b"zero"), "GET", "k")
    expect(b, "OK", "SELECT", "1")
    expect(b, None, "GET", "k")
    expect(b, "OK", "SET", "k", "one")
    expect(c, bulk(b"zero"), "GET", "k")
    expect(c, "OK", "SELECT", "2")
    expect(c, None, "GET", "k")

    for arg, error in (("bad", BAD_INTEGER), ("9223372036854775808", BAD_INTEGER),
                       ("2147483648", INT32_OVERFLOW), ("-1", OUT_OF_RANGE),
                       ("16", OUT_OF_RANGE)):
        expect(b, error, "SELECT", arg)
        assert db_of(b) == 1
    expect(b, {"error": "ERR wrong number of arguments for 'select' command"}, "SELECT")
    assert db_of(b) == 1
    for client, deadline, value in ((a, 4_000_000_000_000, b"zero"), (b, 4_000_000_001_000, b"one")):
        expect(client, 1, "PEXPIREAT", "k", str(deadline))
        expect(client, bulk(value), "GET", "k")
    expect(a, 4_000_000_000_000, "PEXPIRETIME", "k")
    expect(b, 4_000_000_001_000, "PEXPIRETIME", "k")
    expect(c, -2, "PEXPIRETIME", "k")
    expect(c, "OK", "SELECT", "1")
    expect(c, bulk(b"one"), "GET", "k")
    expect(c, 4_000_000_001_000, "PEXPIRETIME", "k")


def exec_fifo(a, b, c):
    emit(scenario="queued SELECT, FIFO routing, and delayed EXEC snapshot")
    before_multi = time_ms(request(c, "TIME"))
    expect(a, "OK", "MULTI")
    for argv in (("TIME",), ("GET", "k"), ("PEXPIRE", "txn", "600000"),
                 ("PEXPIRETIME", "txn"), ("PEXPIRE", "short", "500"),
                 ("SELECT", "1"), ("GET", "k"), ("SELECT", "bad"),
                 ("SELECT", "2147483648"), ("SELECT", "16"),
                 ("DEBUG", "SLEEP", "1"), ("TIME",), ("PEXPIRE", "txn", "600000"),
                 ("PEXPIRETIME", "txn"), ("SET", "after", "db1"),
                 ("SELECT", "0"), ("PTTL", "short"), ("SELECT", "1")):
        expect(a, "QUEUED", *argv)
    assert db_of(a, c) == 0
    expect(b, None, "GET", "after")
    # These writes happen after queueing. The transaction's commands still see them.
    expect(c, "OK", "SELECT", "0")
    expect(c, "OK", "SET", "txn", "zero")
    expect(c, "OK", "SET", "short", "short")
    expect(b, "OK", "SET", "txn", "one")
    after_queue = time_ms(request(c, "TIME"))
    time.sleep(0.25)
    started = time.monotonic()
    reply = request(a, "EXEC")
    elapsed_ms = int((time.monotonic() - started) * 1000)
    after_exec = time_ms(request(c, "TIME"))
    assert isinstance(reply, list) and len(reply) == 18, reply
    snapshot = time_ms(reply[0])
    deadline = snapshot + 600_000
    assert reply == [reply[0], bulk(b"zero"), 1, deadline, 1, "OK", bulk(b"one"),
                     BAD_INTEGER, INT32_OVERFLOW, OUT_OF_RANGE, "OK", reply[0],
                     1, deadline, "OK", "OK", 500, "OK"], reply
    assert before_multi <= after_queue
    assert snapshot - after_queue >= 200 and after_exec - snapshot >= 900
    assert elapsed_ms >= 900
    assert [db_of(client) for client in (a, b, c)] == [1, 1, 0]
    expect(a, bulk(b"db1"), "GET", "after")
    expect(b, bulk(b"db1"), "GET", "after")
    expect(c, None, "GET", "after")
    expect(c, -2, "PTTL", "short")
    expect(c, deadline, "PEXPIRETIME", "txn")
    expect(b, deadline, "PEXPIRETIME", "txn")
    emit(result="EXEC snapshot controls passed", before_multi_ms=before_multi,
         after_queue_ms=after_queue, exec_snapshot_ms=snapshot, after_exec_ms=after_exec,
         exec_elapsed_ms=elapsed_ms, deadline_ms=deadline, in_exec_short_pttl_ms=500)


def interleaved_queues(a, b, c):
    emit(scenario="two open queues, PING/ECHO replies, and excluded wrong-arity SELECT")
    expect(a, "OK", "SELECT", "0")
    expect(b, "OK", "SELECT", "0")
    expect(a, "OK", "MULTI")
    expect(a, "QUEUED", "SELECT", "1")
    expect(b, "OK", "MULTI")
    expect(b, "QUEUED", "SET", "paired", "peer0")
    expect(a, "QUEUED", "SET", "paired", "a1")
    expect(b, "QUEUED", "GET", "paired")
    expect(a, "QUEUED", "PING", "one", "two")
    expect(a, "QUEUED", "ECHO", "hello")
    expect(a, "QUEUED", "PING")
    expect(b, "QUEUED", "PING", "message")
    expect(a, ["OK", "OK", {"error": "ERR wrong number of arguments for 'ping' command"},
               bulk(b"hello"), "PONG"], "EXEC")
    expect(c, None, "GET", "paired")
    expect(b, ["OK", bulk(b"peer0"), bulk(b"message")], "EXEC")
    expect(a, bulk(b"a1"), "GET", "paired")
    expect(b, bulk(b"peer0"), "GET", "paired")
    expect(c, bulk(b"peer0"), "GET", "paired")

    expect(c, "OK", "MULTI")
    expect(c, "QUEUED", "SET", "excluded", "never")
    expect(c, {"error": "ERR wrong number of arguments for 'select' command"}, "SELECT")
    expect(c, {"error": "EXECABORT Transaction discarded because of previous errors."}, "EXEC")
    expect(c, None, "GET", "excluded")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    image = runtime["image"]
    assert reference["release"] == "8.12.0" and runtime["platform"] == "linux/amd64"
    emit(release=reference["release"], source=reference["server"], runtime=runtime)
    with TemporaryDirectory(prefix="redis-clocked-session-") as directory:
        flags = ["--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                 "--dir", "/probe", "--save", "", "--appendonly", "no",
                 "--enable-debug-command", "local"]
        emit(server_argv=["redis-server", *flags], network="host")
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", image, *flags,
        ], text=True, timeout=90).strip()
        try:
            with ExitStack() as stack:
                clients = []
                for name in ("A", "B", "C"):
                    sock = stack.enter_context(connect(Path(directory) / "redis.sock"))
                    client = Client(sock)
                    client.input = RecordedInput(stack.enter_context(client.input))
                    client.name = name
                    clients.append(client)
                info = bytes(request(clients[0], "INFO", "server")["bulk"]).splitlines()
                assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                session(*clients)
                exec_fifo(*clients)
                interleaved_queues(*clients)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL, timeout=10)
    emit(result="all Redis SELECT and clean EXEC assertions passed")


if __name__ == "__main__":
    main()
