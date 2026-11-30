#!/usr/bin/env python3
"""Compare the dense bitmap Lean steps with the Redis C1 image."""

import json
import tomllib

from check import C1, ROOT, TEST, check_redis, lean_cases


def check_bindings(bindings, reference, cases):
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    profile = bindings["profile"]
    assert profile["release"] == inventory["release"] == reference["release"]
    assert profile["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert profile["bitmap_default_roaring"] is False

    bitmap = {row["name"]: row for row in inventory["commands"] if row["family"] == "bitmap"}
    forms = {row["inventory_entry"]: row for row in bindings["forms"]}
    excluded = {row["inventory_entry"]: row for row in bindings["excluded"]}
    assert len(forms) + len(excluded) == len(bindings["forms"]) + len(bindings["excluded"])
    assert forms.keys().isdisjoint(excluded)
    assert forms.keys() | excluded.keys() == bitmap.keys()
    assert {bytes(case["argv"][0]).decode().lower() for case in cases} & bitmap.keys() == forms.keys()

    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    for name, row in (forms | excluded).items():
        assert bitmap[name]["source"] in row["redis_source"]
        if name in forms:
            assert profile["inventory_profile"] in bitmap[name]["profiles"]
            assert "@bitmap" in bitmap[name]["acl"]
            assert any(line.startswith(f'  | {row["constructor"]} (') for line in source)


def main():
    bindings = tomllib.loads((C1 / "data-bindings-bitmaps.toml").read_text())
    reference = json.loads((C1 / bindings["reference"]).read_text())
    empirical = bindings["empirical"]
    cases = lean_cases((ROOT / empirical["fixture"]).relative_to(TEST))
    check_bindings(bindings, reference, cases)
    check_redis(cases, reference, "--bitmap-default-roaring", "no",
                "--proto-max-bulk-len", str(empirical["proto_max_bulk_len"]))


if __name__ == "__main__":
    main()
