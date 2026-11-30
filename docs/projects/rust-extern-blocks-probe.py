"""Check Rust 1.85.0 Edition 2024 extern-member syntax without linking."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


RUSTC = ["rustc", "+1.85.0"]
RUSTC_COMMIT = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"
MODES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]


def probe(name, source, output, parse_error=None, later_error=None, metadata_error=None):
    print(f"{name}: {source}")
    expected_errors = (parse_error, later_error or parse_error, metadata_error or later_error or parse_error)
    for mode, expected in zip(MODES, expected_errors):
        env = os.environ | {"RUSTC_BOOTSTRAP": "1"} if mode.startswith("-Z") else None
        result = subprocess.run(
            RUSTC
            + ["--edition=2024", "--crate-type=lib", "--crate-name=probe",
               "--error-format=json", mode, "-o", str(output), "-"],
            input=source, text=True, capture_output=True, env=env,
        )
        diagnostics = []
        for line in result.stderr.splitlines():
            if line.startswith("{"):
                diag = json.loads(line)
                if diag["level"] == "error" and not diag["message"].startswith("aborting due"):
                    code = (diag["code"] or {}).get("code")
                    diagnostics.append(f"{code}: {diag['message']}" if code else diag["message"])
        if expected is None:
            passed = result.returncode == 0
        else:
            passed = result.returncode != 0 and any(expected in diag for diag in diagnostics)
        if not passed:
            raise RuntimeError(f"{name} ({mode}) expected {expected!r}\n{result.stderr}")
        print(f"  {mode}: {'accepted' if result.returncode == 0 else '; '.join(diagnostics)}")


def probe_parameters(output):
    for scope, template in [
        ("file", "unsafe extern { MEMBER }"),
        ("inline module", "mod m { unsafe extern { #[allow(dead_code)] pub(in crate::m) unsafe MEMBER } }"),
        ("function body", "fn outer() { unsafe extern { MEMBER } }"),
    ]:
        probe(f"wildcard in {scope}", template.replace("MEMBER", "fn f(_: u8);"), output)
        probe(f"mutable binding in {scope}", template.replace("MEMBER", "fn f(mut x: u8);"),
              output, later_error="E0130")
    probe("mixed parameters and trailing comma",
          'unsafe extern "C" { pub safe fn f(_: u8, r#mut: u16, _: *const u8,) -> (); fn g(); }',
          output)
    probe("duplicate names with wildcard", "unsafe extern { fn f(x: u8, _: u8, r#x: u16); }",
          output)
    probe("raw and Unicode mutable bindings", "unsafe extern { safe fn f(mut r#safe: u8, mut é: u8); }",
          output, later_error="E0130")
    probe("lifetime-generic wildcard", "unsafe extern { fn f<'a>(_: &'a u8); }", output)
    probe("attributed wildcard", "unsafe extern { fn f(#[allow(unused)] _: u8); }", output)
    probe("type-generic wildcard", "unsafe extern { fn f<T>(_: T); }", output, metadata_error="E0044")
    for name, member, error in [
        ("destructuring pattern", "fn f((x, _): (u8, u8));", "E0130"),
        ("ref binding", "fn f(ref x: u8);", "E0130"),
        ("receiver", "fn f(&self);", "`self` parameter is only allowed in associated functions"),
        ("foreign function body", "fn f(_: u8) {}", "incorrect function inside `extern` block"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output, later_error=error)
    for name, member, error in [
        ("mutable wildcard", "fn f(mut _: u8);", "must be followed by a named binding"),
        ("raw wildcard", "fn f(r#_: u8);", "cannot be a raw identifier"),
        ("untyped wildcard", "fn f(_);", "found `)`"),
    ]:
        probe(name, f"unsafe extern {{ {member} }}", output, parse_error=error)


def probe_variadics(output):
    for literal, metadata_error in [
        ("", None),
        ('"C"', None),
        ('r##"C"##', None),
        ('"C-unwind"', None),
        ('r#"C-unwind"#', None),
        (r'"\x43"', None),
        ('"cdecl"', None),
        ('"Rust"', "E0045"),
        ('"system"', "E0658"),
        ('"win64"', "E0658"),
        ('"unknown"', "E0703"),
    ]:
        abi = " " + literal if literal else ""
        for params in ["x: i32, ...", "...", "x: i32, args: ...", "r#mut: ...,"]:
            probe(f"variadic ABI {literal or '(omitted)'} with {params}",
                  f"unsafe extern{abi} {{ fn f({params}); }}", output,
                  metadata_error=metadata_error)

    probe("wildcard and inner module with trailing marker comma",
          'mod m { unsafe extern "C-unwind" { #[allow(dead_code)] '
          'pub(in crate::m) unsafe fn f(x: i32, _: i32, ..., ) -> i32; } }', output)
    probe("inline module with wildcard marker",
          'mod m { unsafe extern "C-unwind" { #[allow(dead_code)] '
          'pub(in crate::m) unsafe fn f(_: i32, _: ...,); } }', output)
    for case, params in [
        ("fixed wildcard and marker", "_: i32, ..."),
        ("zero fixed", "..."),
        ("zero fixed with trailing comma", "...,"),
        ("named marker", "x: i32, args: ..."),
        ("named marker with trailing comma", "x: i32, args: ...,"),
        ("named marker with zero fixed", "args: ..."),
        ("named marker with zero fixed and trailing comma", "args: ...,"),
        ("wildcard-named marker", "x: i32, _: ..."),
        ("wildcard-named marker with zero fixed", "_: ...,"),
        ("raw keyword marker", "r#type: ..."),
        ("raw mut marker", "x: i32, r#mut: ...,"),
        ("contextual safe marker", "safe: ..."),
        ("Unicode marker", "é: ...,"),
        ("marker repeating a fixed parameter name", "x: i32, r#x: ..."),
        ("attributed marker", "#[allow(unused)] args: ..."),
        ("trailing marker comma", "x: i32, ...,"),
    ]:
        probe(case, f'unsafe extern "C" {{ safe fn f({params}); }}', output)
    for case, params in [
        ("nonterminal marker", "x: i32, ..., y: i32"),
        ("repeated marker", "x: i32, ..., ..."),
        ("nonterminal named marker", "args: ..., x: i32"),
        ("repeated named markers", "args: ..., more: ..."),
        ("repeated unnamed and named markers", "x: i32, ..., more: ..."),
    ]:
        probe(case, f'unsafe extern "C" {{ fn f({params}); }}', output,
              later_error="must be the last argument")
    for case, params in [
        ("mutable named marker", "mut args: ..."),
        ("mutable raw named marker", "x: i32, mut r#type: ...,"),
        ("ref marker", "ref args: ..."),
        ("destructured marker", "(args, _): ..."),
    ]:
        probe(case, f'unsafe extern "C" {{ fn f({params}); }}', output, later_error="E0130")
    for case, params, error in [
        ("split dots", "x: i32, . . .", "expected parameter name"),
        ("split after two dots", "x: i32, .. .", "unexpected token"),
        ("split before two dots", "x: i32, . ..", "expected parameter name"),
        ("comment between dots", "x: i32, ./**/..", "expected parameter name"),
        ("four dots", "x: i32, ....", "unexpected token"),
        ("missing fixed separator", "x: i32 ...", "found `...`"),
        ("missing separator before named marker", "x: i32 args: ...", "found `args`"),
        ("split named dots", "args: .. .", "expected type"),
        ("comment inside named dots", "args: ./**/..", "expected type"),
        ("four named dots", "args: ....", "found `.`"),
        ("joint colon pair", "args::...", "expected identifier"),
        ("raw wildcard marker", "r#_: ...", "cannot be a raw identifier"),
        ("unraw mut as identifier", "mut: ...", "expected identifier"),
        ("mutable wildcard marker", "mut _: ...", "must be followed by a named binding"),
        ("reserved binder", "gen: ...", "found reserved keyword `gen`"),
        ("receiver marker", "self: ...", "E0743"),
    ]:
        probe(case, f'unsafe extern "C" {{ fn f({params}); }}', output, parse_error=error)


def main():
    version = subprocess.check_output(RUSTC + ["-vV"], text=True)
    if f"commit-hash: {RUSTC_COMMIT}" not in version.splitlines():
        raise RuntimeError(f"unexpected rustc version:\n{version}")
    print(version, end="\n")
    with TemporaryDirectory() as work:
        output = Path(work) / "probe.rmeta"
        for family, declarations in [
            ("function", ["fn f(x: u8) -> u8", "safe fn safe()", "unsafe fn r#safe()"]),
            ("static", ["safe static A: u8", "static B: u8", "unsafe static C: u8"]),
            ("static mut", ["unsafe static mut A: u8", "static mut B: u8", "safe static mut C: u8"]),
        ]:
            public, crate, ancestor = declarations
            probe(family, f"unsafe extern {{ pub {public}; pub(crate) {crate}; }} "
                  "mod m { unsafe extern { #[allow(dead_code)] "
                  f"pub(in crate::m) {ancestor}; }} }}", output)
            probe(f"{family}, non-ancestor restriction",
                  f"mod other {{}} mod m {{ unsafe extern {{ pub(in crate::other) {public}; }} }}",
                  output, later_error="E0742")
        probe("shorthand", "mod m { unsafe extern { pub(self) fn f(); pub(super) static S: u8; } }",
              output)
        probe("enclosing block visibility", "pub unsafe extern { pub fn f(); }",
              output, later_error="E0449")
        probe("restricted enclosing block visibility",
              "mod m { pub(in crate::m) unsafe extern { pub(crate) static X: u8; } }",
              output, later_error="E0449")
        probe("relative path", "mod m { unsafe extern { pub(in m) fn f(); } }",
              output, later_error="relative paths are not supported in visibilities")
        for name, member, error in [
            ("malformed restriction", "pub(foo) static X: u8;", "E0704"),
            ("incomplete path", "pub(in crate::) static X: u8;", "expected identifier"),
            ("duplicate visibility", "pub pub fn f();", "found keyword `pub`"),
            ("safety before visibility", "unsafe pub(crate) static mut X: u8;", "found keyword `pub`"),
            ("late attribute", "pub #[allow(dead_code)] static X: u8;", "not followed by an item"),
            ("raw visibility", "r#pub fn f();", "found keyword `fn`"),
            ("raw qualifier", "pub r#safe fn f();", "not followed by an item"),
            ("missing semicolon", "pub safe fn f()", "found `}`"),
        ]:
            probe(name, f"unsafe extern {{ {member} }}", output, parse_error=error)
        probe_parameters(output)
        probe_variadics(output)


if __name__ == "__main__":
    main()
