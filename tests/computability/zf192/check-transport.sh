#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "Usage: $0 EMPTY_WORK_DIRECTORY" >&2
  exit 2
fi

tests=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$tests" rev-parse --show-toplevel)
lake_cmd=${LAKE:-lake}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
mkdir -p "$1"
work=$(cd "$1" && pwd)
if [[ -n "$(ls -A "$work")" ]]; then
  echo "The upstream source build requires an empty work directory." >&2
  exit 2
fi

git init -q "$work/source"
git -C "$work/source" fetch --depth 1 https://github.com/jamesyc/BusyBeaver.git \
  88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc
git -C "$work/source" checkout -q --detach FETCH_HEAD
git -C "$work/source" apply "$tests/current-pins.patch"
upstream=$work/source/ZF192

python3 - "$repo" "$upstream" <<'PY'
import json
import sys
import tomllib
from pathlib import Path

repo, upstream = map(Path, sys.argv[1:])
toolchain = (repo / "lean-toolchain").read_text()
manifest = json.loads((repo / "lake-manifest.json").read_text())
mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
if (toolchain.strip() != "leanprover/lean4:nightly-2026-11-05"
        or mathlib["rev"] != "569134c2fc750d92baa85d50cd925a7e20a93dd2"):
    sys.exit("The ZF192 source overlay was checked on the Lean and Mathlib pins in docs/projects/zf192.md.")

# Keep the checked-out notices. Reuse the workspace pins for Mathlib and its dependencies.
unrelated = {"cslib", "iris", "LeanTheory"}
manifest["name"] = "ZF192"
manifest["packages"] = [pkg for pkg in manifest["packages"] if pkg["name"] not in unrelated]
(upstream / "lean-toolchain").write_text(toolchain)
(upstream / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")

requires = tomllib.loads((repo / "lakefile.toml").read_text())["require"]
upstream_config = (upstream / "lakefile.toml").read_text()
libraries = upstream_config[upstream_config.index("[[lean_lib]]"):]
config = """name = "ZF192"
weakLeanArgs = ["-j1", "-M8192"]

[leanOptions]
weak.linter.concreteInstances = false
weak.linter.constructorNameAsVariable = false
weak.linter.style.haveILetI = false
weak.linter.unnecessarySeqFocus = false
weak.linter.unnecessarySimpa = false
weak.linter.unreachableTactic = false
weak.linter.unusedSectionVars = false
weak.linter.unusedSimpArgs = false
weak.linter.unusedTactic = false
weak.linter.unusedVariables = false

"""
for package in requires:
    if package["name"] not in unrelated:
        config += "[[require]]\n"
        config += "".join(f"{key} = {json.dumps(value)}\n" for key, value in package.items())
        config += "\n"
(upstream / "lakefile.toml").write_text(config + libraries)

# Keep the upstream declaration verbatim and omit the independent calibration imports.
solution = upstream / "ProofSources/ZF192/Solution.lean"
declaration = solution.read_text().split("theorem nonhalting_of_consistent", 1)[1]
(solution.parent / "Palomar/Nonhalting.lean").write_text(
    "module\n"
    "public import ZF192.Proof.Nonhalting\n"
    "public import ZF192.Statement\n"
    "public import ZF192Support.Palomar.FoundationModels\n"
    "\n@[expose] public section\n\nnamespace PalomarZF192\n\n"
    "theorem nonhalting_of_consistent" + declaration
)
PY

(cd "$repo" && "$lake_cmd" build --wfail +Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Checks)
mkdir -p "$upstream/.lake" "$work/check"
ln -s "$repo/.lake/packages" "$upstream/.lake/packages"
(cd "$upstream" && "$lake_cmd" --no-cache build --wfail +ZF192.Palomar.Nonhalting)
(
  cd "$repo"
  "$lake_cmd" env bash -ec '
    export LEAN_PATH="$1:$2:$LEAN_PATH"
    lean -DautoImplicit=false -DwarningAsError=true --root="$3" \
      -o "$2/Upstream.olean" "$3/Upstream.lean"
    lean -DautoImplicit=false -DwarningAsError=true --root="$3" \
      -o "$2/Transport.olean" "$3/Transport.lean"
  ' check "$upstream/.lake/build/lib/lean" "$work/check" "$tests"
)
