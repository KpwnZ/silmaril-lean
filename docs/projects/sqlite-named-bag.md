# A typed named bag for SQLite exports

`TypedView` gives each selected ambient port its own input and output types,
input domain, and result. Its root list must map exactly to the published
ports of the existing `FunctionBag.Shape`. Look up a root by its API name with
`find?`, then use `port` for its symbol, ABI and effect summary or `contract`
for its typed spec. `obligations` projects every outstanding import with its
name, symbol, ABI and effects. To publish a linked boundary, use the flattened
shape of the existing link witness. [Typed API][api] · [FunctionBag kernel][kernel] ·
[Named source contracts][source-api]

An `Implementation` supplies its entry premises, ordered trace and return
relation. `Implementation.Correct` requires the typed input domain and the
entry premises separately. The return relation can quantify over a final
state and retain its frame. `TypedView.Implements` checks each selected
root against its own implementation. [Worked Lean example][example]

## Diagnostic export bag

There are two independent roots, `isFatalError` and `allowedOp`, in both
diagnostic ELFs. These names are analysis exports for local `STT_FUNC`
symbols. `api.obligations` is empty for these selected leaf extents. Each
symbol uses a signed C `int` from low EDI and produces a C `int` in EAX.
The shared machine effect summary for each root is one eight-byte return-slot
read and zero data writes. `FirstReturn` proves the exact addressed trace
with instruction fetch treated separately.

| Root | C source domain and result |
| --- | --- |
| `isFatalError` | Every signed i32. Returns 0 for `SQLITE_OK`, `SQLITE_BUSY` and `SQLITE_LOCKED`, and 1 otherwise. |
| `allowedOp` | Every signed i32. Returns 1 for the inclusive `TK_EQ` through `TK_GE` interval or the three codes `TK_IN`, `TK_ISNULL`, `TK_IS`, and 0 otherwise. |

```lean
example : SqliteNamedBag.api.find? "allowedOp" = some .allowedOp := rfl
example : (SqliteNamedBag.api.contract .allowedOp).result 51#32 = 1#32 := rfl
```

`sourceReturns` connects the result for each root to evaluation of its
projected typed C body. The separate `gcc_verified` and `clang_verified`
witnesses prove disjoint virtual and file extents, check the per-symbol
instruction listing, and give an Open9 first return for every admitted
entry. The callers supply `EntryMapped` at a load bias and `CallReady`
for the SysV AMD64 stack and return address. The results preserve memory,
FS base and the GPRs other than RAX, RCX, RDX and RSP. RIP receives the
return address and RSP advances by eight. The proof scope is export-set
aggregation. Intra-bag calls, whole-library import satisfaction and
end-to-end composition are outside this scope. [Diagnostic proof][predicates]

The paired canonical `sqlite3_setlk_timeout` proof uses the stock libraries
and an initialized abstract `db` argument. Both diagnostic roots here use the
same diagnostic profile per compiler. [Canonical timeout contract][timeout]

### Exact provenance and trusted inputs

The inputs are the retained `-O2 -fno-inline` GNU C17 SysV LP64 SQLite 3.54.1
shared libraries. The diagnostic GCC ELF SHA-256 is
`3466c1e95e824cda0ac51cd4a350936aae50bcd9d7362e200eb66e4ac35e1f2d`.
The diagnostic Clang ELF SHA-256 is
`c4e727fbbcf703cf10bbcf9a0a1f4c65c749d4e234c8b6ec03f7edef69a96d5f`.
The recorded symbol-table section is 26 and the code section is 12 for each
of these rows. Offsets are both linked virtual addresses and ELF file offsets.
[Exact ELF rows and body SHA-256s][rows] · [Fixture toolchain][fixture]

| Compiler | Symbol | Symbol index | Start | Bytes | Max retirements |
| --- | --- | ---: | ---: | ---: | ---: |
| GCC | `isFatalError` | 255 | `0x112a0` | 19 | 8 |
| GCC | `allowedOp` | 443 | `0x14250` | 38 | 14 |
| Clang | `isFatalError` | 178 | `0x121a0` | 20 | 9 |
| Clang | `allowedOp` | 2123 | `0x87770` | 40 | 15 |

For both compilers, the trusted host extraction ties `isFatalError` to
amalgamation bytes `[3198425, 3198533)` and `allowedOp` to
`[6114322, 6114685)`. The source replay pins the drivers, preprocessing
profiles, transitive headers, macro dumps and full preprocessed units and
compares the two definitions. Clang's AST and the host projection supply the
typed trees to Lean. The host ELF inventory checks the full hashes, symbol
and segment extents and relocation exclusion, and cross-checks GNU and LLVM
instruction boundaries. The Lean listing check checks decoding in the
committed slices. The proofs use the Lean C interpreter and Open9 x86 model
and begin at the projected trees and exact mapped bytes, respectively.
[Source pins][pins] · [Host replay][predicates]

## Retained call cut and getter example

`Retained.api` reads the existing flattened boundary of the retained
`computeYMD+0x1d` cut. It publishes `validJulianDay` and retains
`computeYMD+0x12b:datetimeError` as an open obligation. The replay includes
the earlier `linked_edge_returns_generated` proof for the actual relocated
CALL, its ordered stack store/read, and return to `computeYMD+0x22` under
`Call.Bound` and `Call.Ready`. That proof uses a separate retention ET_REL
object with its own formal parser, placement and host digest evidence.
Six data relocations remain outside the cut.
[Retained object, relocation and model][call]

`Getter.readonly_pair` uses the **handwritten** `sqlite3_stmt_readonly`
query over the same null status and field snapshot. For null, both return 1
and only read the RET slot. For non-null, both return the same saved `readOnly`
bit. GCC reads one byte at RDI+200 and Clang reads four there before the
eight-byte stack read. Each uses its own entry mapping and stack. Both use
the sufficient four-byte snapshot premise. The companion is for
stock ELF extents GCC `0x27470` and Clang `0x1aae0`, 24 bytes each. The host
checks the exact stock ELF and body digests, source expressions and LP64
layout probe. The Lean theorem uses Open9. C use assumes a live SQLite-owned
statement (when non-null) and a stable snapshot. [Getter proof and replay][getter] ·
[Exact stock rows][getter-rows] · [Earlier ordered getters][ordered]

## Checks

```sh
bash examples/sqlite-named-bag/check.sh
make check CHECK_TARGETS='+Silmaril.Semantics.FunctionBag.Spec.Typed.Defs'
```

The standalone command builds with warnings as errors, audits the theorem
axioms and runs LeanChecker on the typed facade, the two prerequisite
composition examples and the new bag example. It uses committed evidence.
Use the diagnostic and retained-object replay commands to rebuild and rejoin
the pinned host evidence. [Diagnostic host replay][predicates] · [Retained replay][call]

[api]: ../../Silmaril/Semantics/FunctionBag/Spec/Typed/Defs.lean
[kernel]: function-bags.md
[source-api]: sqlite-source-specs.md#named-functionbag-api
[example]: ../../examples/sqlite-named-bag/SqliteNamedBag.lean
[predicates]: ../../tools/sqlite-diagnostic-predicates/README.md
[timeout]: sqlite-source-specs.md#canonical-timeout-across-gcc-and-clang
[rows]: ../../tools/sqlite-diagnostic-predicates/records.json
[fixture]: ../../tools/sqlite-pure-fixture/README.md
[pins]: ../../tools/sqlite-diagnostic-predicates/source.json
[call]: sqlite-datetime-bag.md
[getter]: ../../tools/sqlite-getters-batch-e/README.md
[getter-rows]: ../../tools/sqlite-getters-batch-e/records.json
[ordered]: ../../tools/sqlite-getters-batch-d/README.md
