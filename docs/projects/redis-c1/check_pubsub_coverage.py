#!/usr/bin/env python3
"""Check a Pub/Sub coverage shard against pinned Redis metadata."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib


HERE = Path(__file__).resolve().parent
PROFILES = {
    "direct": ("pubsub-coverage.toml", {"subscribe", "unsubscribe", "publish"}),
    "pattern": ("pattern-pubsub-coverage.toml", {"psubscribe", "punsubscribe", "publish"}),
}


def check(redis_source, kind="direct"):
    def git(*argv):
        return subprocess.check_output(["git", "-C", redis_source, *argv], text=True)

    reference = json.loads((HERE / "reference.json").read_text())
    inventory = json.loads((HERE / "inventory.json").read_text())
    coverage = tomllib.loads((HERE / "coverage.toml").read_text())
    filename, forms = PROFILES[kind]
    shard = tomllib.loads((HERE / filename).read_text())

    commit = reference["server"]["commit"]
    if git("rev-parse", "HEAD").strip() != commit or inventory["server_commit"] != commit:
        raise ValueError(f"expected Redis source and inventory at {commit}")
    if (filename not in coverage["shards"]
            or shard["area"] not in coverage["area"]
            or shard["reference"] != "reference.json"
            or shard["inventory"] != "inventory.json"):
        raise ValueError("missing pub/sub shard, area, reference or inventory link")
    if set(shard["form"]) != forms:
        raise ValueError(f"{filename} must cover exactly {sorted(forms)}")
    if kind == "pattern" and shard.get("extends") != PROFILES["direct"][0]:
        raise ValueError("pattern Pub/Sub must link the direct coverage shard")

    profile = shard["profile"]["inventory"]
    rows = {row["name"]: row for row in inventory["commands"] if profile in row["profiles"]}
    for name, form in shard["form"].items():
        metadata = json.loads(git("show", f"{commit}:{form['source']}"))[name.upper()]
        row = rows[name]
        if (row["family"], metadata["group"]) != (shard["area"], shard["area"]):
            raise ValueError(f"unexpected inventory family or command group for {name}")
        if row["source"] != form["source"]:
            raise ValueError(f"unexpected source for {name}")
        if (row["arity"], row["handler"]) != (form["arity"], form["handler"]):
            raise ValueError(f"unexpected inventory arity or handler for {name}")
        if (metadata["arity"], metadata["function"]) != (form["arity"], form["handler"]):
            raise ValueError(f"unexpected pinned arity or handler for {name}")

    evidence = shard["evidence"]
    tracked = set(git("ls-tree", "-rz", "--name-only", commit).split("\0"))
    if missing := set(evidence["server"]) - tracked:
        raise ValueError(f"missing pinned source paths: {sorted(missing)}")
    repo = HERE.parents[2]
    fields = ["notes", "defs", "theorems", "checks", "audit", "probe"]
    if kind == "pattern":
        fields.append("matcher")
    for field in fields:
        if not (repo / evidence[field]).is_file():
            raise ValueError(f"missing local pub/sub evidence: {field}")
    print(f"{filename} matches the {profile} inventory and pinned source at {commit}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("redis_source", help="Git checkout of the Redis commit in reference.json")
    parser.add_argument("--profile", choices=PROFILES, default="direct")
    args = parser.parse_args()
    check(args.redis_source, args.profile)
