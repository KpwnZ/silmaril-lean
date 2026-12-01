#!/usr/bin/env python3
"""Compare framed clocked EXEC with the pinned Redis runtime and the Lean replay."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from check import C1, ROOT, TEST, Client, connect
from check_wire_clocked import check_reply, server_time


SOURCE = "215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2"


def lean_fixture(deadline, snapshot):
    return json.loads(subprocess.check_output([
        "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
        str(TEST / "WireClockedExecDifferential.lean"), str(deadline), str(snapshot),
    ], cwd=ROOT, text=True, timeout=60))


def capture(observer, stable):
    return {
        "dbsize": observer.request(b"DBSIZE"),
        "stable": [
            {"key": entry["key"], "value": observer.lookup(bytes(entry["key"])),
             "deadline": observer.request(b"PEXPIRETIME", bytes(entry["key"]))}
            for entry in stable
        ],
    }


def compare(client, observer, template):
    # Disable background expiry only on the disposable server. No query touches
    # either overdue key before EXEC, so DBSIZE can observe their retention.
    assert observer.request(b"DEBUG", b"SET-ACTIVE-EXPIRE", b"0") == "OK"
    deadline = server_time(observer) + 600
    for key in (b"stale", b"kept"):
        assert observer.request(b"SET", key, b"old") == "OK"
        assert observer.request(b"PEXPIREAT", key, str(deadline).encode()) == 1

    records = []
    snapshot = None
    batch_size = None
    for step in template["steps"]:
        target = (client, observer)[step["client"]]
        is_exec = step["id"] == template["execId"]
        if is_exec:
            for _ in range(200):
                before = server_time(observer)
                if before > deadline:
                    break
                time.sleep(0.01)
            else:
                raise AssertionError("server clock did not advance beyond the stale deadline")
        target.connection.sendall(bytes(step["frame"]))
        reply = target.read_reply()
        if is_exec:
            after = server_time(observer)
            # Calibrate from one absolute deadline. The second setter's
            # deadline and every remaining-TTL observation are exact comparisons.
            batch_size = len(reply)
            snapshot = reply[template["snapshotSlot"]] - template["relativeMs"]
            assert before <= snapshot <= after, (before, snapshot, after)
        records.append((step["id"], reply, capture(observer, step["stable"])))

    assert snapshot is not None
    final = capture(observer, template["final"]["stable"])
    expected = lean_fixture(deadline, snapshot)
    for (frame_id, reply, retained), step in zip(records, expected["steps"], strict=True):
        assert frame_id == step["id"]
        try:
            check_reply(reply, step["reply"])
            assert retained == {key: step[key] for key in ("stable", "dbsize")}, retained
        except AssertionError as error:
            raise AssertionError(f"frame {frame_id}: {error}") from error
    assert final == expected["final"], final
    print(f"Redis 8.12.0 matched {len(records)} outer frames and "
          f"{batch_size} FIFO replies; "
          f"EXEC snapshot {snapshot} within [{before}, {after}], retained DB size {final['dbsize']}")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["server"]["commit"] == SOURCE and reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    assert runtime["platform"] == "linux/amd64"
    template = lean_fixture(10, 11)
    with TemporaryDirectory(prefix="redis-wire-clocked-exec-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--dir", "/probe", "--databases", "1", "--save", "", "--appendonly", "no",
            "--enable-debug-command", "local",
        ], text=True, timeout=90).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as left, connect(path) as right:
                client, observer = Client(left), Client(right)
                with client.input, observer.input:
                    info = bytes(observer.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                    compare(client, observer, template)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL, timeout=10)


if __name__ == "__main__":
    main()
