#!/usr/bin/env python3
"""Bind the backupUpdate call cut to the two pinned diagnostic ET_DYN files."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLS = ROOT / "tools"
BATCH = runpy.run_path(str(TOOLS / "sqlite-pure-batch-b/replay.py"))
PREDICATES = TOOLS / "sqlite-diagnostic-predicates/records.json"
EVIDENCE = ROOT / "Silmaril/Elf/Corpus/SqliteLinkedFatalCall/Evidence.lean"
RECORDS = HERE / "linked-call.json"
CALLER, LEAF = "backupUpdate", "isFatalError"
OPEN = ("sqlite3_mutex_enter@plt", "backupOnePage", "sqlite3_mutex_leave@plt")
DIRECT_CALL = re.compile(r"call ([0-9a-f]+) <([^>]+)>")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def call_target(raw, continuation):
    require(len(raw) == 5 and raw[0] == 0xe8, "expected a five-byte direct CALL")
    relative = int.from_bytes(raw[1:], "little", signed=True)
    return continuation + relative, relative


def selected_call(instruction, extent, leaf, target_name):
    raw = bytes.fromhex(instruction["bytes"])
    continuation = extent["address"] + instruction["offset"] + 5
    address, relative = call_target(raw, continuation)
    match = DIRECT_CALL.fullmatch(instruction["asm"])
    require(match is not None and match[2] == target_name and
            int(match[1], 16) == address == leaf["address"],
            "decoded CALL target differs from the accepted leaf entry")
    return {
        "offset": instruction["offset"],
        "fileOffset": extent["fileOffset"] + instruction["offset"],
        "address": continuation - 5,
        "bytes": raw.hex(),
        "rel32": relative,
        "continuation": continuation,
    }


def rejects(check, reason):
    try:
        check()
    except ValueError:
        return
    raise ValueError(f"negative replay accepted: {reason}")


def extract(build, llvm):
    pins = BATCH["fixture_profiles"]()
    accepted = BATCH["load"](PREDICATES)["profiles"]
    Elf, scan = BATCH["Elf"], BATCH["scan"]
    profiles = {}
    for profile in BATCH["PROFILES"]:
        pin = pins[profile]
        path = build / pin["path"]
        data = path.read_bytes()
        artifact = {"id": profile, "sha256": pin["sha256"], "kind": "shared"}
        image = Elf(data, artifact)
        symbols = image.symbols((CALLER, LEAF))
        census = scan(path, (CALLER, LEAF))
        rows = {name: [r for r in census["symbols"] if r["name"] == name]
                for name in (CALLER, LEAF)}
        require(census["elf_sha256"] == pin["sha256"], "census used a different image")
        for name, matches in rows.items():
            require(len(matches) == 1, f"{profile}: expected one {name} symbol")
            row = matches[0]
            item = symbols[name]
            extent = item["extent"]
            require(row["kind"] == "local-exact" and not item["hasRelocation"] and
                    (row["index"], row["address"], row["file_offset"], row["size"]) ==
                    (extent["symbolIndex"], extent["address"], extent["fileOffset"], extent["size"]) and
                    bytes(item["bytes"]).hex() == row.get("body_hex"),
                    f"{profile}: inconsistent symbol, relocation or instruction inventory for {name}")
            BATCH["cross_check"](path, row, llvm)

        target = accepted[profile]
        leaf = target["rows"][LEAF]
        require(target["profile"] == pin and symbols[LEAF]["extent"] == leaf["extent"] and
                bytes(symbols[LEAF]["bytes"]).hex() == leaf["bodyHex"] and
                sha256(bytes(symbols[LEAF]["bytes"])).hexdigest() == leaf["bodySha256"],
                f"{profile}: leaf differs from the accepted diagnostic predicate")

        extent = symbols[CALLER]["extent"]
        body = rows[CALLER][0]["decode"]
        calls = []
        for insn in body:
            if insn["asm"].startswith("call"):
                match = DIRECT_CALL.fullmatch(insn["asm"])
                require(match is not None, "unexpected non-direct caller call")
                address, _ = call_target(bytes.fromhex(insn["bytes"]),
                                         extent["address"] + insn["offset"] + 5)
                require(address == int(match[1], 16), "call address disagrees with disassembler")
                calls.append((insn, address, match[2]))
        require(tuple(name for _, _, name in calls) == (LEAF, *OPEN),
                "unexpected backupUpdate call inventory")
        first, _, _ = calls[0]
        site = selected_call(first, extent, leaf["extent"], LEAF)
        following = next(insn for insn in body if insn["offset"] == site["offset"] + 5)
        require(following["asm"] == "test eax,eax" and following["bytes"] == "85c0",
                "unexpected continuation instruction")
        site["continuationBytes"] = following["bytes"]

        # Exercise both the full-image gate and the rel32-to-leaf check itself.
        corrupted = bytearray(data)
        corrupted[site["fileOffset"] + 1] ^= 1
        rejects(lambda: Elf(corrupted, artifact), "changed CALL operand in pinned image")
        wrong = {**first, "bytes": corrupted[site["fileOffset"]:site["fileOffset"] + 5].hex()}
        rejects(lambda: selected_call(wrong, extent, leaf["extent"], LEAF), "retargeted rel32")
        shifted = {**leaf["extent"], "address": leaf["extent"]["address"] + 1}
        rejects(lambda: selected_call(first, extent, shifted, LEAF), "substituted leaf entry")
        other = next(name for name in BATCH["PROFILES"] if name != profile)
        rejects(lambda: Elf((build / pins[other]["path"]).read_bytes(), artifact),
                "other diagnostic image under this profile")

        profiles[profile] = {
            "profile": pin,
            "caller": extent,
            "callerBodySha256": rows[CALLER][0]["body_sha256"],
            "leaf": leaf["extent"],
            "leafBodySha256": leaf["bodySha256"],
            "site": site,
            "openCalls": [{"offset": i["offset"], "address": address, "symbol": name}
                          for i, address, name in calls[1:]],
        }
    return {"schema": 1, "caller": CALLER, "leaf": LEAF, "profiles": profiles}


def lean_evidence(records):
    def bytes_term(value):
        return "[" + ", ".join(f"0x{b:02x}" for b in bytes.fromhex(value)) + "]"

    lines = [
        "module", "", "public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Slices", "",
        "/-! Exact caller windows generated by the linked-call replay. -/", "",
        "@[expose] public section", "",
        "namespace Silmaril.Elf.Corpus.SqliteLinkedFatalCall", "",
        "open Silmaril.Elf.LeafBundle (Extent)", "open Silmaril.X86 (Byte)", "",
        "structure Site where",
        "  caller : Extent",
        "  offset : Nat",
        "  callBytes : List Byte",
        "  displacement : BitVec 32",
        "  continuationBytes : List Byte",
        "  mutexEnter : Nat",
        "  backupOnePage : Nat",
        "  mutexLeave : Nat",
        "",
    ]
    for profile, record in records["profiles"].items():
        name = profile.removeprefix("diagnostic-")
        e, site, others = record["caller"], record["site"], record["openCalls"]
        lines += [
            f"def {name}Site : Site :=",
            f"  ⟨⟨SqliteDiagnosticPredicates.{name}Artifact.sha256, {e['symbolTable']},"
            f" {e['symbolIndex']}, {e['sectionIndex']}, {e['fileOffset']:#x}, {e['address']:#x},"
            f" {e['size']}⟩,",
            f"    {site['offset']:#x}, {bytes_term(site['bytes'])}, {site['rel32'] % 2**32:#x},"
            f" {bytes_term(site['continuationBytes'])},",
            "    " + ", ".join(f"{c['offset']:#x}" for c in others) + "⟩",
            "",
        ]
    return "\n".join(lines) + "end Silmaril.Elf.Corpus.SqliteLinkedFatalCall\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="build directory from the pinned SQLite fixture")
    parser.add_argument("--llvm", default="llvm-objdump-19")
    args = parser.parse_args()
    records = extract(args.build.resolve(), args.llvm)
    require(records == BATCH["load"](RECORDS), "linked CALL receipt differs from the pinned records")
    require(lean_evidence(records) == EVIDENCE.read_text(), "Lean linked CALL window differs from the ELF")
    print("Verified both backupUpdate → isFatalError edges, continuations and open call inventories")


if __name__ == "__main__":
    main()
