#!/usr/bin/env python3
"""Generate Lean source and contracts from three pinned SQLite C definitions."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUTPUT = ROOT / "Silmaril/Compiler/C/PureSpec/Sqlite/Generated.lean"
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*\Z")
TYPES = {"int": "i32", "unsigned int": "u32", "long long": "i64"}
WIDTH = {"i32": 32, "u32": 32, "i64": 64}
COMPARISONS = {"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">=": "ge", ">": "lt"}
ENV = {"PATH": os.environ["PATH"], "LC_ALL": "C", "TZ": "UTC", "SOURCE_DATE_EPOCH": "0"}


class Rejected(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(clang, cwd, *args, data=None):
    return subprocess.run(
        [clang, *args], cwd=cwd, env=ENV, input=data, stdout=subprocess.PIPE, check=True
    ).stdout


def provenance(clang, cwd, flags, name):
    dependencies = run(clang, cwd, *flags, "-M", "-MT", "headers", name)
    paths = shlex.split(dependencies.decode().removeprefix("headers:").replace("\\\n", ""))
    headers = sorted(p for p in paths if p != name)
    entries = [(p, digest((cwd / p).read_bytes())) for p in headers]
    return {
        "sourceSha256": digest((cwd / name).read_bytes()),
        "headerCount": len(entries),
        "headerInventorySha256": digest(json.dumps(entries, separators=(",", ":")).encode()),
        "macrosSha256": digest(run(clang, cwd, *flags, "-dM", "-E", name)),
        "preprocessedSha256": digest(run(clang, cwd, *flags, "-E", "-P", name)),
    }


def documents(data):
    decoder = json.JSONDecoder()
    remaining = data.decode().lstrip()
    while remaining:
        node, end = decoder.raw_decode(remaining)
        yield node
        remaining = remaining[end:].lstrip()


def ast(clang, cwd, flags, name, symbol, data=None):
    return documents(run(
        clang, cwd, *flags, "-Xclang", "-ast-dump=json",
        "-Xclang", f"-ast-dump-filter={symbol}", "-fsyntax-only", name, data=data
    ))


def children(node):
    return node.get("inner", [])


def ctype(node):
    raw = node["type"]
    return raw.get("desugaredQualType", raw["qualType"])


def scalar(node):
    ty = ctype(node)
    require(ty in TYPES, f"unsupported scalar type: {ty}")
    return TYPES[ty]


def fits(ty, value):
    width = WIDTH[ty]
    return (0 <= value < 2**width if ty == "u32"
            else -(2**(width - 1)) <= value < 2**(width - 1))


@dataclass(frozen=True)
class Expr:
    ty: str
    op: str
    args: tuple

    def lean(self, indent):
        if self.op == "literal":
            return f"(.literal .{self.ty} {self.args[0]} (by decide))"
        if self.op == "arg":
            return f"(.arg {self.args[0]} (by decide))"
        # Encode C truth conversion with the existing comparison and
        # short-circuit AND nodes. De Morgan lowering still skips the RHS
        # of || whenever the LHS is nonzero.
        if self.op == "compare .ne":
            equal = Expr("i32", "compare .eq", self.args)
            return equal.is_zero().lean(indent)
        if self.op == "or":
            left, right = self.args
            both_zero = Expr("i32", "and", (left.is_zero(), right.is_zero()))
            return both_zero.is_zero().lean(indent)
        operands = [arg.lean(indent + 2) for arg in self.args]
        line = f"(.{self.op} {' '.join(operands)})"
        if "\n" not in line and indent + len(line) <= 96:
            return line
        pad = " " * (indent + 2)
        return f"(.{self.op}\n{pad}" + f"\n{pad}".join(operands) + ")"

    def is_zero(self):
        return Expr("i32", "compare .eq", (self, Expr("i32", "literal", (0,))))

    def constant(self):
        if self.op == "literal":
            return self.args[0]
        if self.op == "arg" or self.op not in {"widen", "signed32", "shl64", "or64"}:
            return None
        values = [arg.constant() for arg in self.args]
        require(all(value is not None for value in values), f"nonconstant {self.op}")
        a = values[0]
        if self.op == "widen":
            return a
        if self.op == "signed32":
            return (a + 2**31) % 2**32 - 2**31
        if self.op == "shl64":
            b = values[1]
            require(a >= 0 and 0 <= b < 64 and fits("i64", a << b), "undefined signed shift")
            return a << b
        return a | values[1]

    def condition(self, names):
        if self.op in {"and", "or"}:
            left, right = self.args
            connect = "∧" if self.op == "and" else "∨"
            return f"({left.condition(names)}) {connect} ({right.condition(names)})"
        if self.op.startswith("compare ."):
            left, right = (arg.spec(names) for arg in self.args)
            op = self.op.removeprefix("compare .")
            if op == "ge":
                return f"{right} ≤ {left}"
            symbol = {"eq": "=", "ne": "≠", "lt": "<", "le": "≤"}[op]
            return f"{left} {symbol} {right}"
        return f"{self.spec(names)} ≠ 0"

    def spec(self, names):
        constant = self.constant()
        if constant is not None:
            return str(constant)
        if self.op == "arg":
            return names[self.args[0]]
        if self.op == "neg32":
            return f"(-{self.args[0].spec(names)})"
        return f"if {self.condition(names)} then 1 else 0"


def expression(node, formals):
    kind = node["kind"]
    tree = children(node)
    ty = scalar(node)
    if kind == "IntegerLiteral" and not tree:
        value = int(node["value"])
        require(value >= 0 and fits(ty, value), "unrepresentable integer literal")
        return Expr(ty, "literal", (value,))
    if kind == "ParenExpr" and len(tree) == 1:
        inner = expression(tree[0], formals)
        require(inner.ty == ty, "parenthesized expression type mismatch")
        return inner
    if kind == "ImplicitCastExpr" and node["castKind"] == "LValueToRValue" and len(tree) == 1:
        ref = tree[0]
        require(ref["kind"] == "DeclRefExpr" and not children(ref), "unsupported lvalue read")
        decl = ref["referencedDecl"]
        key = decl["id"]
        require(decl["kind"] == "ParmVarDecl" and key in formals, "read of a non-formal")
        slot, name, param_ty = formals[key]
        require(decl["name"] == name and scalar(ref) == scalar(decl) == param_ty == ty,
                "formal reference type mismatch")
        return Expr(ty, "arg", (slot,))
    if kind in {"ImplicitCastExpr", "CStyleCastExpr"} and len(tree) == 1:
        require(node["castKind"] == "IntegralCast", "unsupported cast")
        arg = expression(tree[0], formals)
        op = {("i32", "i64"): "widen", ("u32", "i32"): "signed32"}.get((arg.ty, ty))
        require(op is not None, "unsupported integer conversion")
        return Expr(ty, op, (arg,))
    if kind == "UnaryOperator" and len(tree) == 1 and node["opcode"] == "-":
        arg = expression(tree[0], formals)
        require(arg.ty == ty == "i32" and not node["isPostfix"], "unsupported negation")
        return Expr(ty, "neg32", (arg,))
    if kind == "BinaryOperator" and len(tree) == 2:
        left, right = (expression(child, formals) for child in tree)
        opcode = node["opcode"]
        if opcode in COMPARISONS:
            require(left.ty == right.ty and ty == "i32", "comparison operand types differ")
            if opcode == ">":
                left, right = right, left
            return Expr(ty, f"compare .{COMPARISONS[opcode]}", (left, right))
        op = {
            ("&&", "i32", "i32", "i32"): "and",
            ("||", "i32", "i32", "i32"): "or",
            ("<<", "i64", "i32", "i64"): "shl64",
            ("|", "i64", "i64", "i64"): "or64",
        }.get((opcode, left.ty, right.ty, ty))
        require(op is not None, f"unsupported binary operator: {opcode}")
        return Expr(ty, op, (left, right))
    raise Rejected(f"unsupported expression: {kind}")


@dataclass(frozen=True)
class Return:
    value: Expr

    def lean(self, indent):
        return f".ret {self.value.lean(indent + 5)}"

    def spec(self, names, indent):
        return self.value.spec(names)


@dataclass(frozen=True)
class Branch:
    test: Expr
    yes: Return | Branch
    no: Return | Branch

    def lean(self, indent):
        pad = " " * (indent + 2)
        return (f".branch {self.test.lean(indent + 8)}\n"
                f"{pad}({self.yes.lean(indent + 2)})\n{pad}({self.no.lean(indent + 2)})")

    def spec(self, names, indent):
        pad = " " * indent
        return (f"if {self.test.condition(names)} then {self.yes.spec(names, indent + 2)}\n"
                f"{pad}else {self.no.spec(names, indent)}")


def without_void_zero(stmts):
    """Erase only the inert (void)0 emitted for release-mode assertions."""
    remaining = []
    for stmt in stmts:
        value = stmt
        while value["kind"] == "ParenExpr" and len(children(value)) == 1:
            value = children(value)[0]
        if value["kind"] == "CStyleCastExpr" and value["castKind"] == "ToVoid":
            require(ctype(value) == "void" and len(children(value)) == 1,
                    "invalid void expression")
            value = children(value)[0]
            while value["kind"] == "ParenExpr" and len(children(value)) == 1:
                value = children(value)[0]
            require(value["kind"] == "IntegerLiteral" and value.get("value") == "0"
                    and ctype(value) == "int" and not children(value),
                    "discard must be exactly (void)0")
        else:
            remaining.append(stmt)
    return remaining


def body(stmts, formals):
    require(stmts, "possible fallthrough")
    first, *rest = stmts
    tree = children(first)
    if first["kind"] == "ReturnStmt" and len(tree) == 1 and not rest:
        result = expression(tree[0], formals)
        require(result.ty == "i32", "unexpected return type")
        return Return(result)
    if first["kind"] == "IfStmt" and len(tree) == 2 and rest:
        cond, yes = tree
        require(yes["kind"] == "ReturnStmt", "expected an early return")
        test = expression(cond, formals)
        require(test.ty == "i32", "unsupported condition type")
        return Branch(test, body([yes], formals), body(rest, formals))
    raise Rejected(f"unsupported statement: {first['kind']}")


def declaration(nodes, symbol):
    definitions = [
        node for node in nodes if node.get("name") == symbol
        and node["kind"] == "FunctionDecl"
        and any(child["kind"] == "CompoundStmt" for child in children(node))
    ]
    require(len(definitions) == 1, f"expected one definition of {symbol}")
    node = definitions[0]
    relevant = [n for n in children(node) if n["kind"] != "FullComment"]
    *params, code = relevant
    require(code["kind"] == "CompoundStmt" and node.get("storageClass") in (None, "static"),
            "unsupported function declaration")
    require(all(p["kind"] == "ParmVarDecl" and not children(p) for p in params),
            "unsupported formal or function attribute")
    names = [p.get("name", "") for p in params]
    require(all(IDENT.fullmatch(n) for n in names) and len(set(names)) == len(names)
            and "_" not in names, "unsupported formal name")
    param_c = ", ".join(p["type"]["qualType"] for p in params) or "void"
    require(ctype(node) == f"int ({param_c})", "unsupported C function signature")
    return node, params, names, children(code)


def extract(nodes, symbol, *, release_asserts=False):
    node, params, names, stmts = declaration(nodes, symbol)
    types = [scalar(p) for p in params]
    formals = {p["id"]: (i, name, ty) for i, (p, name, ty) in enumerate(zip(params, names, types))}
    return node, names, types, body(without_void_zero(stmts) if release_asserts else stmts, formals)


def source_span(node, source, filename, symbol):
    start, stop = (node["range"][key] for key in ("begin", "end"))
    start = start.get("expansionLoc", start)
    stop = stop.get("expansionLoc", stop)
    loc = node["loc"]
    offset = loc["offset"]
    require(loc["file"] == filename and source[offset:offset + loc["tokLen"]] == symbol.encode(),
            "definition is outside the pinned amalgamation")
    begin = start["offset"]
    end = stop["offset"] + stop["tokLen"]
    require(0 <= begin <= loc["offset"] < end <= len(source) and source[end-1:end] == b"}",
            "invalid declaration byte span")
    return begin, end


def render(symbol, names, types, tree, span):
    params = ", ".join(f".{ty}" for ty in types)
    binders = "".join(f" («{name}» : Int)" for name in names)
    names = [f"«{name}»" for name in names]
    impl = f"fun | [{', '.join(names)}] => {' '.join([symbol, *names])} | _ => 0"
    return f"""def {symbol}{binders} : Int :=
  {tree.spec(names, 2)}

def {symbol}Contract : Contract where
  symbol := "{symbol}"
  source := sourceSpan {span[0]} {span[1]}
  signature := ⟨[{params}], .i32⟩
  result := {impl}

def {symbol}Body : Body [{params}] .i32 :=
  {tree.lean(2)}
"""


def generate(clang, pin):
    path = ROOT / pin["source"]
    flags = pin["flags"]
    source = path.read_bytes()
    require(digest(source) == pin["provenance"]["sourceSha256"], "original source hash mismatch")
    actual = provenance(clang, path.parent, flags, path.name)
    require(actual == pin["provenance"], "preprocessor provenance mismatch (headers, macros or TU)")
    outputs = [f"""module

public import Silmaril.Compiler.C.PureSpec.Defs

/-! Generated by examples/sqlite-source-spec/generate.py from the pinned SQLite amalgamation. -/

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite

def sourceSpan (start stop : Nat) : Source :=
  ⟨"{pin['source']}",
    "{actual['sourceSha256']}", start, stop,
    "{actual['preprocessedSha256']}"⟩
"""]
    for entry in pin["functions"]:
        symbol = entry["symbol"]
        node, names, types, tree = extract(ast(clang, path.parent, flags, path.name, symbol), symbol)
        span = source_span(node, source, path.name, symbol)
        require(list(span) == entry["bytes"], f"source span changed for {symbol}")
        outputs.append(render(symbol, names, types, tree, span))
    outputs.append("end Silmaril.Compiler.C.PureSpec.Sqlite\n")
    return "\n".join(outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang-19", type=lambda s: str(Path(s).resolve()) if "/" in s else s)
    parser.add_argument("--emit", action="store_true", help="print generated Lean (default checks committed output)")
    options = parser.parse_args()
    pin = json.loads((HERE / "source.json").read_text())
    executable = shutil.which(options.clang)
    require(executable is not None, "could not find the pinned clang-19")
    clang = Path(executable).resolve()
    require(digest(clang.read_bytes()) == pin["clangSha256"], "expected the pinned Clang executable")
    generated = generate(clang, pin)
    if options.emit:
        sys.stdout.write(generated)
    else:
        require(OUTPUT.read_text() == generated, "generated Lean is stale")
        print("Pinned preprocessing, source spans and generated Lean match")


if __name__ == "__main__":
    try:
        main()
    except (Rejected, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
