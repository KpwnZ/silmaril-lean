"""Check Rust 1.85.0 Edition 2024 extern-member visibility without linking."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


RUSTC = ["rustc", "+1.85.0"]
RUSTC_COMMIT = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"
MODES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]


def probe(name, source, output, parse_error=None, later_error=None):
    print(f"{name}: {source}")
    for mode in MODES:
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
        expected = parse_error if mode == MODES[0] else (later_error or parse_error)
        if expected is None:
            passed = result.returncode == 0
        else:
            passed = result.returncode != 0 and any(expected in diag for diag in diagnostics)
        if not passed:
            raise RuntimeError(f"{name} ({mode}) expected {expected!r}\n{result.stderr}")
        print(f"  {mode}: {'accepted' if result.returncode == 0 else '; '.join(diagnostics)}")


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


if __name__ == "__main__":
    main()
