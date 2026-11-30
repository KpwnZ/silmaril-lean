#!/usr/bin/env python3
"""Compare the sparse-array handlers with the pinned Redis C1 runtime."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, Client, connect, lean_cases


def check_bindings(cases, reference):
    bindings = tomllib.loads((C1 / "data-bindings-arrays.toml").read_text())
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    ledger = tomllib.loads((C1 / bindings["coverage_ledger"]).read_text())
    queue = tomllib.loads((C1 / bindings["queue"]).read_text())
    area, family = bindings["area"], bindings["family"]
    batch = next(batch for batch in queue["batch"] if batch["id"] == bindings["queue_batch"])
    assert batch["area"] == area and batch["selectors"] == [f"@{family}"]
    assert family in ledger["area"][area]["families"]
    assert bindings["profile"]["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]

    profile = bindings["profile"]["inventory_profile"]
    assert profile == queue["scope"]
    rows = {row["name"]: row for row in inventory["commands"]
            if row["family"] == family and profile in row["profiles"]}
    forms = bindings["forms"]
    modeled = {form["inventory_entry"] for form in forms}
    deferred = {form["inventory_entry"] for form in bindings["deferred"]}
    assert len(modeled) == len(forms) and len(deferred) == len(bindings["deferred"])
    assert modeled.isdisjoint(deferred) and modeled | deferred == rows.keys()
    assert {bytes(case["argv"][0]).decode().lower() for case in cases} & rows.keys() == modeled
    for form in forms + bindings["deferred"]:
        assert form["form"].split()[0].lower() == form["inventory_entry"]

    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    for form in forms:
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in source)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")
    for name, row in rows.items():
        assert row["source"] == bindings["source"]["command_registry_pattern"].format(inventory_entry=name)
    return set(rows)


def unsigned_reply(value):
    # Wide logical integers are decimal bulk replies under RESP2.
    return {"bulk": list(str(value).encode())} if value >= 2**63 else value


def check_store(client, entries):
    assert client.request(b"DBSIZE") == sum(item["value"] is not None for item in entries)
    for item in entries:
        key, expected = bytes(item["key"]), item["value"]
        if expected is None or "array" not in expected:
            assert client.lookup(key) == expected, (key, expected)
            continue

        slots = expected["array"]
        indices = [index for index, _ in slots]
        assert indices and indices == sorted(set(indices)), (key, slots)
        assert client.request(b"TYPE", key) == "array", key
        assert client.request(b"ARLEN", key) == unsigned_reply(indices[-1] + 1), (key, slots)
        # Matching occupancy and every expected slot also rules out extra occupied slots.
        assert client.request(b"ARCOUNT", key) == len(slots), (key, slots)
        read = client.request(b"ARMGET", key, *(str(index).encode() for index in indices))
        assert read == [{"bulk": value} for _, value in slots], (key, slots)


def check_model(cases, reference, path, roots):
    with connect(path) as connection:
        client = Client(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        live = client.request(b"COMMAND", b"LIST", b"FILTERBY", b"ACLCAT", b"array")
        assert {bytes(name["bulk"]).decode() for name in live} == roots
        for index, case in enumerate(cases, 1):
            argv = [bytes(arg) for arg in case["argv"]]
            expected = case["reply"]
            if argv[0] == b"ARLEN" and isinstance(expected, int):
                expected = unsigned_reply(expected)
            actual = client.request(*argv)
            assert actual == expected, (index, argv, actual, expected)
            try:
                check_store(client, case["store"])
            except AssertionError as error:
                raise AssertionError(f"store mismatch after step {index}: {argv!r}") from error


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    cases = lean_cases("ArraysDifferential.lean")
    roots = check_bindings(cases, reference)

    with TemporaryDirectory(prefix="redis-arrays-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            check_model(cases, reference, Path(directory) / "redis.sock", roots)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(f"Redis {reference['release']}: matched {len(roots)} array roots and reply/store after {len(cases)} steps")


if __name__ == "__main__":
    main()
