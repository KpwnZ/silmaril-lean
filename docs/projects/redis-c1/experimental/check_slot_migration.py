#!/usr/bin/env python3
"""Check pinned Redis sources and probe single-slot client routing on three primaries."""

import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tomllib

from check_stable_cluster import (
    BINARY_KEY, CROSSSLOT, HERE, NULL, OK, WRONGTYPE, check_source as check_stable_source,
    connect, run_live, wait_ready,
)


TRYAGAIN = (b"-", b"TRYAGAIN Multiple keys request during rehashing of slot")


def check_source(source, reference):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args])

    commit = reference["server"]["commit"]
    if git("rev-parse", "HEAD").decode().strip() != commit:
        raise ValueError(f"expected Redis source at {commit}")
    stable = tomllib.loads((HERE / "stable-cluster.toml").read_text())
    check_stable_source(source, stable, reference)

    shard = tomllib.loads((HERE / "slot-migration.toml").read_text())
    coverage = tomllib.loads((HERE.parent / "coverage.toml").read_text())
    if "experimental/slot-migration.toml" not in coverage["shards"] or shard["area"] not in coverage["area"]:
        raise ValueError("slot migration shard is missing from the coverage ledger")
    for path, digest in (shard["source_sha256"] | shard["upstream_test_sha256"]).items():
        if sha256(git("show", f"{commit}:{path}")).hexdigest() != digest:
            raise ValueError(f"pinned digest differs for {path}")
    asking = json.loads(git("show", f"{commit}:src/commands/asking.json"))["ASKING"]
    if asking["arity"] != 1 or asking.get("key_specs") or asking["reply_schema"] != {"const": "OK"}:
        raise ValueError("unexpected ASKING command schema")
    for name in stable["registry_arities"]:
        command = json.loads(git("show", f"{commit}:src/commands/{name}.json"))[name.upper()]
        if "ASKING" in command["command_flags"]:
            raise ValueError(f"{name} bypasses the connection ASKING flag")
    for path in shard["evidence"].values():
        if not (HERE.parents[3] / path).is_file():
            raise ValueError(f"missing shard evidence: {path}")
    print("Source: Redis commit, migration source and upstream test digests, and ASKING schema passed")


def redirect(code, slot, port):
    return (b"-", f"{code} {slot} 127.0.0.1:{port}".encode())


def probe(nodes, ports):
    source, importer, third = nodes
    slot = 5061
    stays, arrives = b"{bar}stays", b"{bar}arrives"
    absent, missing, list_key = b"{bar}absent", b"{bar}missing", b"{bar}list"
    ask = redirect("ASK", slot, ports[1])
    moved = redirect("MOVED", slot, ports[0])
    value = (b"$", b"arrived")
    node_ids = []

    def record_id(reply):
        if reply[0] != b"$":
            return False
        node_ids.append(reply[1])
        return True

    for node in (source, importer):
        node(record_id, "CLUSTER", "MYID")
    source_id, importer_id = node_ids

    source(OK, "SET", stays, "stays")
    source(OK, "SET", "baz", "different slot, same owner")
    importer(OK, "SET", BINARY_KEY, "local stable slot")
    importer(OK, "CLUSTER", "SETSLOT", str(slot), "IMPORTING", source_id)
    source(OK, "CLUSTER", "SETSLOT", str(slot), "MIGRATING", importer_id)

    # ASKING is a bit, has no prior-ASK prerequisite, and belongs to one connection.
    importer(moved, "GET", arrives)
    importer(OK, "ASKING")
    importer(OK, "ASKING")
    with ExitStack() as stack:
        other = connect(stack, ports[1])
        other(moved, "GET", arrives)
    importer(OK, "SET", arrives, value[1])
    importer(moved, "GET", arrives)

    source((b"$", b"stays"), "GET", stays)
    source(ask, "GET", arrives)
    source(ask, "DEL", absent, missing)
    source(TRYAGAIN, "DEL", stays, arrives)
    source(CROSSSLOT, "DEL", stays, "baz")
    third(OK, "ASKING")
    third(moved, "GET", arrives)

    importer(OK, "ASKING")
    importer(value, "GET", arrives)
    importer(moved, "GET", arrives)
    importer(OK, "ASKING")
    importer(WRONGTYPE, "LPOP", arrives)
    importer(moved, "GET", arrives)

    importer(moved, "DEL", arrives, missing)
    for keys in ((arrives, missing), (absent, missing)):
        importer(OK, "ASKING")
        importer(TRYAGAIN, "DEL", *keys)
        importer(moved, "GET", arrives)
    importer(OK, "ASKING")
    importer((b":", b"0"), "DEL", absent, absent)
    importer(OK, "ASKING")
    importer(NULL, "GET", absent)
    importer(OK, "ASKING")
    importer(CROSSSLOT, "DEL", arrives, "baz")
    importer(moved, "GET", arrives)
    importer(OK, "ASKING")
    importer(redirect("MOVED", 12182, ports[2]), "GET", "foo")
    importer(moved, "GET", arrives)
    importer(OK, "ASKING")
    importer((b"$", b"local stable slot"), "GET", BINARY_KEY)
    importer(moved, "GET", arrives)

    importer(OK, "ASKING")
    importer((b":", b"1"), "LPUSH", list_key, "head")
    importer(OK, "ASKING")
    importer((b":", b"2"), "DEL", arrives, list_key)
    importer(OK, "ASKING")
    importer(NULL, "GET", arrives)
    importer(OK, "ASKING")
    importer(OK, "SET", arrives, value[1])
    source((b"$", b"stays"), "GET", stays)
    source((b"$", b"different slot, same owner"), "GET", "baz")
    source((b":", b"1"), "DEL", stays, stays)
    print("Live: ASK/MOVED payloads, source and importer TRYAGAIN, one-shot ASKING, precedence and stored values passed")

    # Observe the settled view after the harness assigns the now-empty source's slot.
    for node in (importer, source, third):
        node(OK, "CLUSTER", "SETSLOT", str(slot), "NODE", importer_id)
    wait_ready(nodes)
    for node in (source, third):
        node(redirect("MOVED", slot, ports[1]), "GET", arrives)
    importer(value, "GET", arrives)
    print("Live: after handoff, the new owner executes directly and the other nodes return MOVED")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="check a pinned upstream source checkout")
    parser.add_argument("--live", action="store_true", help="run the pinned Docker image")
    args = parser.parse_args()
    if not args.source and not args.live:
        parser.error("select --source, --live, or both")
    reference = json.loads((HERE.parent / "reference.json").read_text())
    if args.source:
        check_source(args.source, reference)
    if args.live:
        run_live(reference, exercise=probe)


if __name__ == "__main__":
    main()
