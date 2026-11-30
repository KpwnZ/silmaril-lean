#!/usr/bin/env python3
"""Bind and kernel-replay ordered field queries for the matched SQLite 3.54.1 ELFs."""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "tools" / tool) for tool in ("sqlite-leaf-bundle", "sqlite-pure-fixture")]
from elf import Elf
from replay import cross_check
from scan import scan

FIXTURE = ROOT / "tools/sqlite-pure-fixture/fixture.json"
FIXTURE_SHA256 = "a9df95f55ba2c82be4d83e2c7c6c0844c1d8aa68099db328cde32acb7d41a782"
SOURCE_SHA256 = {
    "sqlite3.c": "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52",
    "sqlite3.h": "d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c",
}
PROFILES = {"matrix-3.54.1-gcc": "gcc", "matrix-3.54.1-clang": "clang-19"}
FLAGS = [
    "-O2", "-m64", "-march=x86-64", "-mtune=generic", "-fPIC", "-fno-builtin", "-fno-lto",
    "-pthread", "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION=1",
    "-DSQLITE_MAX_MMAP_SIZE=0", "-DSQLITE_DEFAULT_MMAP_SIZE=0",
]
GETTERS = {
    "sqlite3_backup_remaining": ("backupRemaining", [("rdi", 60, 4, "sqlite3_backup.nRemaining")]),
    "sqlite3_backup_pagecount": ("backupPagecount", [("rdi", 64, 4, "sqlite3_backup.nPagecount")]),
    "sqlite3_db_mutex": ("dbMutex", [("rdi", 24, 8, "sqlite3.mutex")]),
    "sqlite3_value_encoding": ("valueEncoding", [("rdi", 22, 1, "sqlite3_value.enc")]),
    "sqlite3_vtab_distinct": ("vtabDistinct", [("rdi", 112, 4, "appended HiddenIndexInfo.eDistinct")]),
    "sqlite3_context_db_handle": ("contextDbHandle", [
        ("rdi", 0, 8, "sqlite3_context.pOut"), ("previous", 24, 8, "sqlite3_value.db"),
    ]),
    "sqlite3_user_data": ("userData", [
        ("rdi", 8, 8, "sqlite3_context.pFunc"), ("previous", 8, 8, "FuncDef.pUserData"),
    ]),
}
NAMESPACE = "Silmaril.X86.SqliteGetters.Stock35401"
MODULE = f"{NAMESPACE}.Thms"
THMS = ROOT / (MODULE.replace(".", "/") + ".lean")
AUDIT = "SqliteGettersBatchDAudit"
LAKE = os.environ.get("LAKE", "lake")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def json_text(value):
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def open_elf(raw, profile, pin):
    return Elf(raw, {"id": profile, "sha256": pin["sha256"], "kind": "shared"})


def layout_receipt(build, path, cc):
    source = build / "3.54.1/source"
    for name, digest in SOURCE_SHA256.items():
        require(sha256((source / name).read_bytes()).hexdigest() == digest,
                f"{name}: pinned source/header digest mismatch")
    macros = (path.parent / "macros.txt").read_bytes()
    definitions = {row.split()[1]: row.split(maxsplit=2)[-1]
                   for row in macros.decode().splitlines() if row.startswith("#define ")}
    absent = ("SQLITE_ENABLE_API_ARMOR", "SQLITE_DEBUG", "SQLITE_OMIT_VIRTUALTABLE")
    require(all(name not in definitions for name in absent) and
            definitions.get("SQLITE_VERSION_NUMBER") == "3054001" and
            definitions.get("SQLITE_THREADSAFE") == "1" and
            definitions.get("NDEBUG") == "1", f"{cc}: unexpected SQLite macro profile")
    subprocess.run([cc, *FLAGS, "-I", source, "-fsyntax-only", HERE / "layout.c"], check=True)
    return {"macrosSha256": sha256(macros).hexdigest(), "absentMacros": list(absent),
            "definedMacros": {name: definitions[name]
                              for name in ("SQLITE_VERSION_NUMBER", "SQLITE_THREADSAFE", "NDEBUG")}}


def collect(build, llvm):
    fixture = FIXTURE.read_bytes()
    require(sha256(fixture).hexdigest() == FIXTURE_SHA256, "fixture profile digest mismatch")
    pins = json.loads(fixture)["profiles"]
    rows, profiles = [], {}
    for profile, cc in PROFILES.items():
        pin = pins[profile]
        path = build / pin["path"]
        elf = open_elf(path.read_bytes(), profile, pin)
        profiles[profile] = {"path": pin["path"], "elfSha256": pin["sha256"],
                             **layout_receipt(build, path, cc)}
        observed = elf.symbols(GETTERS)
        candidates = scan(path, GETTERS)["symbols"]
        for symbol, (query, loads) in GETTERS.items():
            matches = [row for row in candidates if row["name"] == symbol]
            require(len(matches) == 1 and symbol in observed, f"{profile}: missing or ambiguous {symbol}")
            (candidate,) = matches
            cross_check(path, candidate, llvm)
            extent = observed[symbol]["extent"]
            body = bytes(observed[symbol]["bytes"])
            require(candidate["binding"] == "GLOBAL" and candidate["visibility"] == "DEFAULT" and
                    extent["address"] == candidate["address"] and extent["size"] == candidate["size"] and
                    extent["fileOffset"] == candidate["file_offset"] and
                    extent["symbolIndex"] == candidate["index"] and body.hex() == candidate["body_hex"] and
                    not observed[symbol]["hasRelocation"], f"{profile}: unbound {symbol} extent")
            # scan() supplies a complete decode only when no dynamic relocation write crosses it.
            reads = [{"base": base, "offset": offset, "width": width, "field": field}
                     for base, offset, width, field in loads]
            reads.append({"base": "rsp", "offset": 0, "width": 8, "field": "return slot"})
            theorem = f"{NAMESPACE}.{cc.split('-')[0]}_{symbol}"
            rows.append({"profile": profile, "symbol": symbol, "abi": "sysv64", "entryOffset": 0,
                         "extent": extent, "bodyHex": body.hex(), "bodySha256": sha256(body).hexdigest(),
                         "plan": f"{NAMESPACE}.{query}Plan", "spec": f"{NAMESPACE}.{query}Spec",
                         "instructionStream": [instr["asm"] for instr in candidate["decode"]],
                         "fieldReadBound": len(loads), "reads": reads, "theorem": theorem})
    counts = {symbol: len({tuple(row["instructionStream"]) for row in rows if row["symbol"] == symbol})
              for symbol in GETTERS}
    return {"schema": "sqlite-getters-batch-d/v1", "fixturePR": 5510, "fixtureSha256": FIXTURE_SHA256,
            "sourceSha256": SOURCE_SHA256, "profiles": profiles, "distinctStreams": counts,
            "crossBinaryReuseCredit": sum(n > 1 for n in counts.values()), "rows": rows}


def short_name(name):
    return name.rsplit(".", 1)[-1]


def body_term(address, raw):
    return f"⟨0x{address:x}, [{', '.join(f'0x{byte:02x}' for byte in raw)}]⟩"


def render_thms(rows):
    lines = [
        "module", "",
        "public import Silmaril.X86.SqliteGetters.Stock35401.Defs",
        "import Silmaril.X86.SqliteGetters.Thms", "",
        "/-! Exact final-ELF getter entries. Replay checks this table against the pinned images. -/", "",
        "@[expose] public section", "", f"namespace {NAMESPACE}", "",
    ]
    for row in rows:
        name, plan, spec = map(short_name, (row["theorem"], row["plan"], row["spec"]))
        body = body_term(row["extent"]["address"], bytes.fromhex(row["bodyHex"]))
        lines += [
            f"def {name}_body : Body := {body}", "",
            f"theorem {name} :",
            f"    {plan}.Correct {spec} {name}_body :=",
            f"  readPlan_sound (maxReads := {row['fieldReadBound']}) (by decide +kernel)", "",
        ]
    return "\n".join([*lines, f"end {NAMESPACE}", ""])


def verify_records(records, actual):
    require(json_text(records) == json_text(actual), "strict batch D record mismatch")


def must_reject(action, message):
    try:
        action()
    except ValueError as error:
        if message in str(error):
            return
        raise
    raise ValueError(f"strict replay accepted an invalid input: {message}")


def negative_host_checks(actual, build):
    for key, value in (("bodyHex", "c3"), ("profile", "matrix-3.54.1-clang"), ("fieldReadBound", 0)):
        altered = deepcopy(actual)
        altered["rows"][0][key] = value
        must_reject(lambda: verify_records(altered, actual), "record mismatch")
    profiles = json.loads(FIXTURE.read_text())["profiles"]
    gcc, clang = (profiles[profile] for profile in PROFILES)
    raw = bytearray((build / gcc["path"]).read_bytes())
    raw[actual["rows"][0]["extent"]["fileOffset"]] ^= 1
    must_reject(lambda: open_elf(raw, "matrix-3.54.1-gcc", gcc), "artifact digest mismatch")
    must_reject(lambda: open_elf((build / clang["path"]).read_bytes(), "matrix-3.54.1-gcc", gcc),
                "artifact digest mismatch")
    print("Rejected changed receipt byte, profile and read bound, plus changed and swapped ELFs", flush=True)


def audit_source(rows):
    lines = [
        "module", "", f"public import {MODULE}", "import Silmaril.X86.SqliteGetters.Thms", "",
        "open Silmaril.X86 Silmaril.X86.SqliteGetters", f"open {NAMESPACE}", "",
        "public section", "",
    ]
    names = ["readPlan_sound", "readPlan_accesses_le", *(row["theorem"] for row in rows)]
    for row in rows:
        name, plan = map(short_name, (row["theorem"], row["plan"]))
        bound = row["fieldReadBound"]
        raw = bytes.fromhex(row["bodyHex"])
        changed = body_term(row["extent"]["address"], bytes([raw[0] ^ 1]) + raw[1:])
        for suffix, check in [
            ("short_bound", f"{plan}.check {bound - 1} {name}_body"),
            ("changed_byte", f"{plan}.check {bound} {changed}"),
        ]:
            test = f"{name}_{suffix}"
            lines += [f"theorem {test} : {check} = false := by decide +kernel", ""]
            names.append(test)
    for query, base, result, offset in (
        ("contextDbHandle", "output", "db", 24),
        ("userData", "func", "value", 8),
    ):
        outside = f"{query}_second_span_outside"
        missing = f"{query}_second_span_unreadable"
        signature = f"{{m : MState}} {{{base} {result} : Word}}"
        address = f"{base}.toNat + {offset}"
        premise = f"¬ {query}Plan.Readable m.memory (m.core.read .rdi) ({base}, {result})"
        lines += [
            f"theorem {outside} {signature}",
            f"    (h : 2 ^ 47 < {address} + 8) : {premise} :=",
            "  fun reads => Nat.not_lt_of_ge reads.2.2.1 h", "",
            f"theorem {missing} {signature}",
            f"    (h : m.memory.readBytes ({address}) 8 = none) : {premise} := by",
            "  intro reads",
            "  have held := reads.2.2.2",
            f"  change Ext.HoldsLE m.memory ({address}) 8 {result} at held",
            "  simp [Ext.HoldsLE, h] at held", "",
        ]
        names += [outside, missing]
    return "\n".join([*lines, *(f"#print axioms {name}" for name in names), ""]), len(names)


def kernel_replay(rows, out):
    source = out / f"{AUDIT}.lean"
    audit, print_count = audit_source(rows)
    source.write_text(audit)
    subprocess.run([LAKE, "build", "--wfail", f"+{MODULE}"], cwd=ROOT, check=True)
    lean = [LAKE, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    axioms = subprocess.check_output(
        [*lean, "--root", out, "-o", out / f"{AUDIT}.olean", source], cwd=ROOT, text=True,
        stderr=subprocess.STDOUT,
    )
    print(axioms, end="", flush=True)
    (out / "axioms.txt").write_text(axioms)
    reports = re.split(r"\n(?=')", axioms.strip())
    require(len(reports) == print_count, "incomplete axiom report")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for report in reports:
        if report.endswith("does not depend on any axioms"):
            continue
        match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", report)
        require(match and {name.strip() for name in match[1].split(",")} <= allowed,
                f"unexpected axioms: {report}")
    lake_path = subprocess.check_output([LAKE, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), lake_path]))
    for module in ("Silmaril.X86.SqliteGetters.Defs", "Silmaril.Proofs.X86.SqliteGetters.Sound",
                   "Silmaril.X86.SqliteGetters.Thms", f"{NAMESPACE}.Defs", MODULE, AUDIT):
        subprocess.run([*lean, ROOT / "tools/compiler-explorer/Replay.lean"], cwd=ROOT, check=True,
                       env=dict(env, SILMARIL_REPLAY_MODULE=module))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="build directory from sqlite-pure-fixture/replay.py")
    parser.add_argument("out", type=Path, help="new replay output directory")
    parser.add_argument("--records", type=Path, default=HERE / "records.json")
    parser.add_argument("--llvm", default="llvm-objdump-19")
    args = parser.parse_args()
    build, out = args.build.resolve(), args.out.resolve()
    actual = collect(build, args.llvm)
    verify_records(json.loads(args.records.read_text()), actual)
    require(THMS.read_text() == render_thms(actual["rows"]), "Lean final-ELF rows disagree with the receipts")
    negative_host_checks(actual, build)
    out.mkdir(parents=True)
    kernel_replay(actual["rows"], out)
    (out / "checked-records.json").write_text(json_text(actual))
    print(f"Replayed {len(actual['rows'])} exact linked entries", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(getattr(error, "output", None) or str(error))
