#!/usr/bin/env python3
"""Probe the Rust 1.85.0 Edition 2024 parser used for the numeric literal slice.

Run with python3 after rustup toolchain install 1.85.0 --profile minimal.
The AST dump and crate-root-only modes run before name resolution and type checking.
"""

import os
import re
import subprocess


RUSTC = ["rustup", "run", "1.85.0", "rustc"]
COMMIT = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"
LITERAL = re.compile(
    r'kind: (Integer|Float),\s+symbol: "([^"]+)",\s+'
    r'suffix: (?:None|Some\(\s*"([^"]+)",\s*\))'
)


def probe(body, mode):
    return subprocess.run(
        [*RUSTC, "--edition=2024", "--crate-type=lib", "-Z", mode, "-"],
        input=f"fn probe() {{ {body} }}\n",
        encoding="utf-8",
        capture_output=True,
        env={**os.environ, "RUSTC_BOOTSTRAP": "1"},
    )


def check_ast(expr, literals, kinds):
    result = probe(f"let _ = {expr};", "unpretty=ast-tree")
    if result.returncode:
        raise SystemExit(f"{expr!r}: {result.stderr}")
    actual_literals = LITERAL.findall(result.stdout)
    actual_kinds = re.findall(r"kind: (\w+)\(", result.stdout)[3:]  # Fn, Let, Init
    if (actual_literals, actual_kinds) != (literals, kinds.split()):
        raise SystemExit(f"{expr!r}: unexpected AST {actual_literals!r}, {actual_kinds!r}")


def check_parse(body, error=None):
    result = probe(body, "parse-crate-root-only")
    if error is None and result.returncode == 0:
        return
    if error is not None and result.returncode != 0 and error in result.stderr:
        return
    raise SystemExit(f"{body!r}: unexpected parse status {result.returncode}\n{result.stderr}")


def main():
    version = subprocess.check_output([*RUSTC, "-Vv"], text=True)
    if f"commit-hash: {COMMIT}" not in version.splitlines():
        raise SystemExit(f"unexpected rustc version:\n{version}")

    # Integer and float tokens retain the written number in the parser AST.
    check_ast("/*λ*/ 0b__1_0_", [("Integer", "0b__1_0_", "")], "Lit")
    for kind, spellings in [
        ("Integer", ["0o_7_1", "0x_Af_09", "0x1f32"]),
        ("Float", ["1.", "1_2.3_4E-5_6", "7e+8_9"]),
    ]:
        for spelling in spellings:
            check_ast(spelling, [(kind, spelling, "")], "Lit")
    check_ast("12_3.m()", [("Integer", "12_3", "")], "MethodCall Lit")
    check_ast("1e2()", [("Float", "1e2", "")], "Call Lit")
    check_ast("(*0b1)(0xF,1e2)", [
        ("Integer", "0b1", ""), ("Integer", "0xF", ""), ("Float", "1e2", ""),
    ], "Call Paren Unary Lit Lit Lit")
    check_ast("&0xF.m(1.) = a = 0o7", [
        ("Integer", "0xF", ""), ("Float", "1.", ""), ("Integer", "0o7", ""),
    ], "Assign AddrOf MethodCall Lit Lit Assign Path Lit")

    # These forms are admitted by rustc's parser and outside this Lean increment.
    for kind, spelling, suffix in [
        ("Integer", "1", "f32"), ("Integer", "0b1", "u8"), ("Integer", "0o7", "usize"),
        ("Integer", "0xF", "tag"), ("Float", "1.0", "f32"), ("Float", "1e2", "λ"),
    ]:
        check_ast(spelling + suffix, [(kind, spelling, suffix)], "Lit")
    check_ast("1..2", [("Integer", "1", ""), ("Integer", "2", "")], "Range Lit Lit")
    check_ast("-1e2", [("Float", "1e2", "")], "Unary Lit")
    for spelling in ["0b1", "0o7", "0xF", "1e2"]:
        check_parse(f"let _ : [T; {spelling}]; f::<{spelling}>(); let {spelling} = 1;")
    check_parse("""let _ = (true, false, 'a', b'a', "a", r#"a"#, b"a", br"a", c"a", cr"a");""")

    check_parse("let _ = 0b2;", "invalid digit for a base 2 literal")
    check_parse("let _ = 1e+;", "expected at least one digit in exponent")
    check_parse("let _ = 0xF tail;", "found `tail`")
    print("Rust 1.85.0 Edition 2024 numeric literal parse probes passed")


if __name__ == "__main__":
    main()
