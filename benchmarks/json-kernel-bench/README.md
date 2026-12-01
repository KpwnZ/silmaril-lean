# JSON kernel benchmarks: list vs KBytes/KTokens

Deterministic kernel-reduction wall-clock measurements comparing the RFC 8259
JSON demo's list-based path (`Silmaril.Formats.JsonDemo.{Lexer.Defs,Defs}`)
against the KBytes cursor path
(`Silmaril.Formats.JsonDemo.{KLexer.Defs,KParser.Defs}`).

## Background

The JSON demo exposes two independent representations:

| Path | Lex input | Token store | Byte access | Token access |
|------|-----------|-------------|-------------|--------------|
| List | `List UInt8` | `List Token` | `List.head?` O(1)/step | `List.head?` O(1)/step |
| K | `KBytes` | `KTokens Token` (balanced `Seq .left`) | `KBytes.get?` varies | `Seq.get?` O(log n)/step |

**KBytes leaf vs balanced tree.**
`klexBytes : List UInt8 → Except LexError KLexed` packs the input into a
single unbounded KBytes leaf via `KBytes.leaf n (KBytes.leVal bytes)`.
Each byte access on that leaf requires
`(leVal_value >>> 8*offset) % 256` — bignum shift on an n×8-bit number,
costing O(n / W) per access where W = 64.
For n bytes this gives O(n² / W) total byte accesses vs O(n) for the list path.

The K path's O(log n) per-access advantage applies when the KBytes tree is
**already balanced with bounded leaves** (e.g. from a production `KBytes.canon
4096` buffer).  `klexBytes` is a convenience wrapper for prototyping; production
code feeds `klex` a pre-built balanced tree.

This benchmark measures both paths on the same `List UInt8` input so that the
input construction cost is equal and the kernel can observe the difference in
byte/token access patterns.

## Kernel evidence

`JsonFixture.lean` proves seven small-workload examples via kernel `rfl` —
definitional equality in Lean's kernel, with no axioms beyond the standard
(`propext`, `Classical.choice`, `Quot.sound`):

```
example : lex arr123 = .ok arr123Lex := rfl                          -- list lex
example : (klexBytes arr123).map (·.toLexed) = .ok arr123Lex := rfl  -- K lex projected
example : parse arr123 = .ok arr123Val := rfl                         -- list parse
example : kparseBytes arr123 = .ok arr123Val := rfl                   -- K parse
example : parse arr123 = kparseBytes arr123 := rfl                    -- agreement
-- ... and 4 further examples on obj1 and ntf
```

Compile the fixture:
```sh
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
time lake env lean -DautoImplicit=false -DwarningAsError=true \
    benchmarks/json-kernel-bench/JsonFixture.lean
```

## Timing benchmark

`bench.py` times five probes for each array size n:

| Probe | Statement | Measures |
|-------|-----------|---------|
| `list-lex` | `lex bytes = .ok lex_expected` | List cursor lex |
| `k-lex` | `(klexBytes bytes).map (·.toLexed) = .ok lex_expected` | Leaf KBytes lex + project |
| `list-parse` | `parse bytes = .ok value` | List lex + parse |
| `k-parse` | `kparseBytes bytes = .ok value` | Leaf KBytes lex + parse |
| `list-parse-stage` | `parseTokens lex_expected = .ok value` | List parse only (pre-lexed) |

The workload is the compact JSON array `[0,1,...,n-1]`.
Expected values are computed by the Python model; `rfl` forces the kernel to
confirm them.  Each probe runs in an isolated temp file; `maxHeartbeats` is
disabled.  Wall-clock time includes ~0.3 s Lean start-up and import, constant
across all probes.

```sh
# Build once:
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
# Run the benchmark (default sizes 10, 30, 100):
python3 -I benchmarks/json-kernel-bench/bench.py
# Custom sizes:
python3 -I benchmarks/json-kernel-bench/bench.py 10 30 50 100 200
```

Output columns: `n`, `probe`, `seconds`, `status`.

## Measured results

The table below was produced at commit `b03320f30e` (branch
`codex/json-kbytes-cursor-ktokens`) with Lean `nightly-2026-11-05` (Lake
5.0.0) on the CI infrastructure.  Run `bench.py` after building to reproduce:

```sh
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
python3 -I benchmarks/json-kernel-bench/bench.py 10 30 100
```

| n | probe | seconds | status |
|---:|-------|--------:|--------|
| _pending_ | _run bench.py after CI build_ | | |

The fixture (`JsonFixture.lean`) verifies on the fixture-build step of CI
(see the Makefile rule in `check-integrations-tools`) with wall-clock time
reported by `time lake env lean`.

**Expected pattern** (from the byte-access analysis above):

- For small n (≤ 30), both paths are fast (< 1 s), dominated by import overhead.
- For n ≥ 50, `list-lex` / `list-parse` are faster than `k-lex` / `k-parse`
  because `klexBytes` uses a single unbounded leaf and each `get?` call does
  O(n/64) bignum arithmetic vs O(1) `List.tail`.
- `list-parse-stage` is the fastest for `n ≥ 30` because it skips lex entirely.
- For the K path's log-n advantage: replace `klexBytes bytes` with
  `klex (KBytes.canon 4096 (KBytes.leaf bytes.length (KBytes.leVal bytes)))`.
  The canonicalisation adds one O(n) pass but each subsequent `get?` is bounded
  by the leaf size (≤ 4096 bytes → ≤ 64 bignum limbs).

## Notes

- Microbenchmarks do not prove asymptotic or speedup claims.
- Each probe is a single run; no averaging.  Re-run for stability.
- Times include Lean import (~0.3 s) and are therefore not suitable for
  sub-second measurements.
- `kParseTokens` uses `Seq.get?` (O(log n) tree traversal per token) vs
  `parseTokens`'s O(1) `List.head?`.  For the benchmark sizes the constant
  factor is visible.
- Span data (`KToken.span`) is a by-product of the K lex pass and not present
  in the list path; this benchmark does not evaluate span correctness (that is
  covered by `KLexer.Tests`).
