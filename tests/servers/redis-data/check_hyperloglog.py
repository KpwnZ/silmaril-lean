#!/usr/bin/env python3
"""Compare the PFADD shard with the pinned standalone Redis image."""

from itertools import groupby
import json

from check import C1, check_redis, lean_cases


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    cases = lean_cases("HyperLogLogDifferential.lean")
    for limit, group in groupby(cases, key=lambda case: case["sparseMaxBytes"]):
        print(f"hll-sparse-max-bytes {limit}", flush=True)
        check_redis(list(group), reference, "--hll-sparse-max-bytes", str(limit))


if __name__ == "__main__":
    main()
