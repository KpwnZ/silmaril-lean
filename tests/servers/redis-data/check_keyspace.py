#!/usr/bin/env python3
"""Check the keyspace bindings and compare Lean steps with pinned Redis."""

import json
import tomllib

from check import C1, ROOT, check_redis, lean_cases


def check_bindings(bindings, cases, reference):
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    rows = {row["name"]: row for row in inventory["commands"]}
    profile = bindings["profile"]
    assert profile["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]

    covered = {form["inventory_entry"] for form in bindings["forms"]}
    deferred = {form["inventory_entry"] for form in bindings["deferred"]}
    assert len(covered) == len(bindings["forms"])
    assert len(deferred) == len(bindings["deferred"])
    assert covered & deferred == {"copy"}
    assert deferred == {"keys", "randomkey", "dbsize", "flushdb", "flushall",
                        "copy", "sort", "sort_ro", "scan"}
    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    for form in bindings["forms"]:
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in source)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")
    for form in bindings["forms"] + bindings["deferred"]:
        name = form["inventory_entry"]
        assert form["form"].split()[0].lower() == name
        assert profile["inventory_profile"] in rows[name]["profiles"]
        assert rows[name]["source"] in form["redis_source"]

    requests = [tuple(bytes(arg) for arg in case["argv"]) for case in cases]
    setup = {"set", "lpush", "hset", "sadd", "zadd", "arset", "xadd", "xdel"}
    assert {args[0].decode().lower() for args in requests} == covered | setup
    type_cases = [case for args, case in zip(requests, cases) if args[0] == b"TYPE"]
    assert {case["reply"] for case in type_cases} == set(bindings["integration"]["type_cases"].values())
    stream_lengths = {
        len(item["value"]["stream"])
        for case in type_cases if case["reply"] == "stream"
        for item in case["store"] if item["key"] == case["argv"][1]
    }
    assert stream_lengths == {0, 1}
    copy_options = {args[3:] for args in requests if args[0] == b"COPY"}
    assert {(), (b"REPLACE",), (b"replace", b"DB", b"0", b"REPLACE")} <= copy_options


def main():
    bindings = tomllib.loads((C1 / "data-bindings-keyspace.toml").read_text())
    reference = json.loads((C1 / bindings["reference"]).read_text())
    cases = lean_cases(ROOT / bindings["empirical"]["fixture"])
    check_bindings(bindings, cases, reference)
    profile = bindings["empirical"]
    for list_limit, hash_limit in zip(profile["list_max_listpack_size"],
                                      profile["hash_max_listpack_entries"], strict=True):
        print(f"list-max-listpack-size {list_limit}, hash-max-listpack-entries {hash_limit}", flush=True)
        check_redis(cases, reference, "--list-max-listpack-size", str(list_limit),
                    "--hash-max-listpack-entries", str(hash_limit))


if __name__ == "__main__":
    main()
