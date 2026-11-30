#!/usr/bin/env python3
"""Compare the clock-free typed string handlers with the pinned Redis C1 image."""

import json
from pathlib import Path
import tomllib

from check import C1, ROOT, check_redis, lean_cases


def fixture_form(argv):
    command = bytes(argv[0]).decode("ascii").lower()
    if command in {"del", "lpush"} or (command == "set" and len(argv) == 3):
        return None  # Foundation commands used to set up fixture stores.
    if command != "set":
        return command
    options = [bytes(arg) for arg in argv[3:]]
    if options[0] in {b"IFEQ", b"IFNE"}:
        del options[1]  # Comparison operand, which can be arbitrary bytes.
    return "-".join([command, *(token.decode("ascii").lower() for token in options)])


def check_bindings(bindings, cases, reference):
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    entries = {row["name"]: row for row in inventory["commands"]}
    ledger = tomllib.loads((C1 / bindings["coverage_ledger"]).read_text())
    queue = tomllib.loads((C1 / bindings["sequential_queue"]).read_text())
    batch = next(batch for batch in queue["batch"] if batch["id"] == bindings["queue_batch"])
    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    profile = bindings["profile"]
    forms = bindings["forms"]

    observed = {fixture_form(case["argv"]) for case in cases} - {None}
    names = {form["id"] for form in forms}
    assert len(names) == len(forms) and names == observed, (names - observed, observed - names)
    assert profile["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    for form in forms:
        name = form["inventory_entry"]
        row = entries[name]
        assert profile["inventory_profile"] in row["profiles"]
        assert row["family"] in ledger["area"][batch["area"]]["families"]
        assert f"@{row['family']}" in batch["selectors"]
        assert row["source"] == bindings["sources"]["registry_path"].format(inventory_entry=name)
        assert any(line.startswith(f"  | {name} (") for line in source)
        expected_coverage = "partial" if name in bindings["excluded_forms"] else "full"
        assert form["coverage"] == expected_coverage


def main():
    bindings = tomllib.loads((C1 / "data-bindings-strings.toml").read_text())
    reference = json.loads((C1 / bindings["reference"]).read_text())
    cases = lean_cases(Path(bindings["empirical"]["fixture"]).name)
    check_bindings(bindings, cases, reference)
    check_redis(cases, reference)
    print(f"Matched all {len(bindings['forms'])} form bindings")


if __name__ == "__main__":
    main()
