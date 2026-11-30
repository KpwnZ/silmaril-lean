#!/usr/bin/env python3
"""Compare decoded stream steps with the pinned Redis standalone-core runtime."""

import json
import tomllib

from check import C1, ROOT, check_redis, lean_cases


def check_bindings(cases, reference):
    ledger = tomllib.loads((C1 / "data-bindings-streams.toml").read_text())
    inventory = json.loads((C1 / ledger["inventory"]).read_text())
    rows = {row["name"]: row for row in inventory["commands"]}
    forms = ledger["forms"]
    names = {form["inventory_entry"] for form in forms}
    scaffolding = {"set", "del", "get", "mget", "lpush", "armset", "arget", "arset"}
    commands = {bytes(case["argv"][0]).decode().lower() for case in cases}
    assert len(names) == len(forms) and commands == names | scaffolding
    assert ledger["profile"]["release"] == inventory["release"] == reference["release"]
    assert ledger["pin"]["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert ledger["pin"]["docs_commit"] == reference["documentation"]["commit"]
    defs = (ROOT / ledger["model"]["defs"]).read_text().splitlines()
    files = ledger["source_sha256"]
    docs = ledger["docs_sha256"]
    for form in forms:
        row = rows[form["inventory_entry"]]
        assert row["family"] == "stream" and ledger["profile"]["inventory_profile"] in row["profiles"]
        assert row["source"] in form["redis_source"]
        assert all(path in files for path in form["redis_source"]) and form["docs"] in docs
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in defs)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")
    return ledger["empirical"]["stream_node_max_entries"]


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    cases = lean_cases("StreamDifferential.lean")
    for node_size in check_bindings(cases, reference):
        print(f"stream-node-max-entries {node_size}", flush=True)
        check_redis(cases, reference, "--stream-node-max-entries", str(node_size))


if __name__ == "__main__":
    main()
