#!/usr/bin/env python3
"""Replay the two pinned SQLite timeout profiles and generate the typed Lean contract."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from generate import (
    HERE, ROOT, Branch, Rejected, ast, body, children, ctype, declaration, digest, require, run,
    source_span,
)

SYMBOL = "sqlite3_setlk_timeout"
PROTOTYPE = ("sqlite3 *", "int", "int")
PROFILES = {"gcc": "gcc", "clang": "clang-19"}
GUARDS = ("SQLITE_ENABLE_SETLK_TIMEOUT", "SQLITE_ENABLE_API_ARMOR")
PIN_FILE = HERE / "timeout-source.json"
OUTPUT = ROOT / "Silmaril/Compiler/C/PureSpec/Sqlite/Timeout/Generated.lean"
MATRIX_PINS = ROOT / "tools/sqlite-pure-leaf/timeout-pins.json"
SOURCE_ARG = "../source/sqlite3.c"


@dataclass(frozen=True)
class Discard:
    slot: int
    ty: str
    next: object

    def lean(self, indent):
        pad = " " * (indent + 2)
        return f".discard (ty := .{self.ty}) {self.slot} (by decide)\n{pad}({self.next.lean(indent + 2)})"

    def spec(self, names, indent):
        return self.next.spec(names, indent)


def operand(node):
    parts = children(node)
    require(len(parts) == 1, "discard expects one operand")
    return parts[0]


def discard(node, params):
    require(node["kind"] == "CStyleCastExpr" and node["castKind"] == "ToVoid"
            and ctype(node) == "void", "expected a void discard")
    read = operand(node)
    require(read["kind"] == "ImplicitCastExpr" and read["castKind"] == "LValueToRValue",
            "discard expects an initialized formal read")
    ref = operand(read)
    while ref["kind"] == "ParenExpr":
        require(ctype(ref) == ctype(read) and ref["valueCategory"] == "lvalue",
                "discard changes the formal type or value category")
        ref = operand(ref)
    require(ref["kind"] == "DeclRefExpr" and not children(ref) and ref["valueCategory"] == "lvalue",
            "discard expects a direct formal read")
    decl = ref["referencedDecl"]
    for slot, ty in ((0, "sqlite3Ptr"), (2, "i32")):
        formal = params[slot]
        if decl["id"] == formal["id"]:
            require(decl["kind"] == "ParmVarDecl" and decl["name"] == formal["name"]
                    and ctype(ref) == ctype(read) == ctype(decl) == ctype(formal),
                    "discard formal type mismatch")
            return slot, ty
    raise Rejected("discard may read only the db or flags formal")


def extract(nodes):
    node, params, names, stmts = declaration(nodes, SYMBOL)
    require(tuple(ctype(p) for p in params) == PROTOTYPE and names == ["db", "ms", "flags"],
            "expected the SQLite timeout prototype")
    require(len(stmts) == 4 and stmts[0]["kind"] == "IfStmt", "expected one early return and two discards")
    test_return, db, flags, last_return = stmts
    scalar_formal = {params[1]["id"]: (0, names[1], "i32", "ParmVarDecl")}
    tree = body([test_return, last_return], scalar_formal, "i32", lambda stmts: stmts)
    db_slot, db_type = discard(db, params)
    flags_slot, flags_type = discard(flags, params)
    require((db_slot, flags_slot) == (0, 2), "expected discards in prototype order")
    return node, names, Branch(tree.test, tree.yes,
                               Discard(db_slot, db_type, Discard(flags_slot, flags_type, tree.no)))


def macro_map(raw):
    macros = {}
    for line in raw.decode().splitlines():
        match = re.fullmatch(r"#define ([A-Za-z_][A-Za-z_0-9]*)(.*)", line)
        require(match is not None, "invalid macro dump")
        macros[match[1]] = match[2].strip()
    for guard in GUARDS:
        require(guard not in macros, f"{guard} must be absent")
    for name, expected in {
        "__x86_64__": "1", "__LP64__": "1", "__CHAR_BIT__": "8",
        "__BYTE_ORDER__": "__ORDER_LITTLE_ENDIAN__",
        "__SIZEOF_POINTER__": "8", "__SIZEOF_INT__": "4",
        "__STDC_VERSION__": "201710L",
    }.items():
        require(macros.get(name) == expected, f"unexpected C17 SysV LP64 macro: {name}")
    require(macros.get("__INT_MAX__") in ("2147483647", "0x7fffffff"), "unexpected signed int range")


def profile_data(compiler, cwd, flags, source_arg=SOURCE_ARG):
    macros = run(compiler, cwd, *flags, "-dM", "-E", source_arg)
    normalized_macros = ("\n".join(sorted(macros.decode().splitlines())) + "\n").encode()
    deps = run(compiler, cwd, *flags, "-M", "-MT", "headers", source_arg)
    paths = shlex.split(deps.decode().removeprefix("headers:").replace("\\\n", ""))
    headers = [(p, digest((cwd / p).read_bytes())) for p in sorted(paths) if p != source_arg]
    preprocessed = run(compiler, cwd, *flags, "-E", "-P", source_arg)
    return {
        "headerCount": len(headers),
        "headerInventorySha256": digest(json.dumps(headers, separators=(",", ":")).encode()),
        "preprocessedSha256": digest(preprocessed),
    }, normalized_macros, preprocessed


def shared_definition(preprocessed):
    text = preprocessed.decode()
    typedefs = re.findall(r"(?m)^typedef\s+struct\s+sqlite3\s+sqlite3;[ \t]*$", text)
    matches = re.findall(rf"(?ms)^[ \t]*int {SYMBOL}\([^\n]*\)\s*\{{.*?^\}}", text)
    require(len(typedefs) == len(matches) == 1, "expected one preprocessed timeout definition and typedef")
    return " ".join((typedefs[0] + " " + matches[0]).split())


def flags_for(pin, root):
    return [value.replace("{root}", str(root)) for value in pin["flags"]]


def stage_source(pin, root):
    source = ROOT / pin["source"]
    output = root / "source"
    output.mkdir()
    for name, sha in pin["sourceFiles"].items():
        data = (source.parent / name).read_bytes()
        require(digest(data) == sha, f"source hash mismatch: {name}")
        (output / name).write_bytes(data)
    return (output / "sqlite3.c").read_bytes()


def render(pin, names, tree):
    scalar_names = names[1:]
    formals = ", ".join(f'⟨"{name}", .{ty}⟩'
                        for name, ty in zip(names, ("sqlite3Ptr", "i32", "i32")))
    return f"""module

public import Silmaril.Compiler.C.PureSpec.Sqlite.Timeout.Defs

/-! Generated by examples/sqlite-source-spec/generate_timeout.py from the pinned timeout profiles. -/

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite.Timeout

def {SYMBOL} (ms : Int) : Int :=
  {tree.spec(scalar_names, 2)}

def {SYMBOL}Contract : Contract where
  symbol := "{SYMBOL}"
  source := ⟨"{pin['source']}",
    "{pin['sourceFiles']['sqlite3.c']}", {pin['bytes'][0]}, {pin['bytes'][1]},
    "{pin['profiles']['clang']['preprocessedSha256']}"⟩
  formals := [{formals}]
  result := fun | .cons _ (.cons ms (.cons _ .nil)) => {SYMBOL} (BitVec.toInt ms)

def {SYMBOL}Body : Body ({SYMBOL}Contract.formals.map (·.type)) :=
  {tree.lean(2)}

end Silmaril.Compiler.C.PureSpec.Sqlite.Timeout
"""


def check_rejections(compilers, root, flags):
    for label, compiler in compilers.items():
        for guard in GUARDS:
            # Run this macro probe on an empty TU. The SQLite TU itself
            # diagnoses SETLK_TIMEOUT=0 before it can supply a usable dump.
            raw = run(compiler, root / f"{label}-O2", *flags, f"-D{guard}=0", "-dM", "-E",
                      "-x", "c", "-", data=b"")
            try:
                macro_map(raw)
            except Rejected as error:
                require(str(error) == f"{guard} must be absent", "unexpected profile rejection")
            else:
                raise Rejected(f"accepted {label} with {guard}=0")

    for statement in ("(void)*db", "(void)(db+1)", "(void)external()", "(void)global"):
        snippet = f"""typedef struct sqlite3 {{ int field; }} sqlite3;
int external(void);
int global;
int {SYMBOL}(sqlite3 *db, int ms, int flags) {{
  if (ms < -1) return 25;
  {statement};
  (void)flags;
  return 0;
}}
""".encode()
        nodes = ast(compilers["clang"], root, ["-std=gnu17", "-nostdinc", "-x", "c"], "-",
                    SYMBOL, data=snippet)
        try:
            extract(nodes)
        except Rejected as error:
            require(str(error).startswith("discard "), "unexpected discard rejection")
        else:
            raise Rejected(f"accepted invalid discard: {statement}")


def generate(pin, root, *, check_negative):
    original = stage_source(pin, root)
    flags = flags_for(pin, root)
    matrix_pins = json.loads(MATRIX_PINS.read_text())
    require(matrix_pins["symbol"] == SYMBOL, "unexpected matrix symbol")
    compilers = {}
    definitions = {}
    for label, command in PROFILES.items():
        executable = shutil.which(command)
        require(executable is not None, f"missing {command}")
        compiler = Path(executable).resolve()
        expected = pin["profiles"][label]
        require(digest(compiler.read_bytes()) == expected["driverSha256"], f"{label} driver hash mismatch")
        cwd = root / f"{label}-O2"
        cwd.mkdir()
        version = run(compiler, cwd, "--version").decode().splitlines()[0]
        require(version == expected["version"], f"{label} version mismatch")
        require(run(compiler, cwd, "-dumpmachine").decode().strip() == expected["target"],
                f"{label} target mismatch")
        info, macros, preprocessed = profile_data(compiler, cwd, flags)
        macro_map(macros)
        require(info == {key: expected[key] for key in info}, f"{label} headers or TU hash mismatch")
        macro_pin = matrix_pins["profiles"][f"matrix-3.54.1-{label}"]["macros_sha256"]
        require(digest(macros) == macro_pin, f"{label} matrix macro hash mismatch")
        definitions[label] = shared_definition(preprocessed)
        compilers[label] = compiler
    definition = definitions["clang"]
    require(definition == definitions["gcc"], "GCC and Clang timeout definitions differ")
    require(digest(definition.encode()) == pin["sharedDefinitionSha256"], "shared definition hash mismatch")

    clang = compilers["clang"]
    node, names, tree = extract(ast(clang, root / "clang-O2", flags, SOURCE_ARG, SYMBOL))
    require(list(source_span(node, original, SOURCE_ARG, SYMBOL)) == pin["bytes"], "source span mismatch")
    _, pp_names, pp_tree = extract(ast(clang, root, ["-std=gnu17", "-nostdinc", "-x", "c"], "-",
                                      SYMBOL, data=definition.encode()))
    require((names, tree) == (pp_names, pp_tree), "typed projection differs after preprocessing")
    if check_negative:
        check_rejections(compilers, root, flags)
    return render(pin, names, tree)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print Lean after checking both source profiles")
    options = parser.parse_args()
    pin = json.loads(PIN_FILE.read_text())
    with TemporaryDirectory(prefix="sqlite-timeout-") as scratch:
        generated = generate(pin, Path(scratch), check_negative=not options.emit)
    if options.emit:
        sys.stdout.write(generated)
    else:
        require(OUTPUT.read_text() == generated, "generated timeout Lean is stale")
        print("GCC and Clang source profiles, typed projection, and rejection probes passed")


if __name__ == "__main__":
    try:
        main()
    except (Rejected, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
