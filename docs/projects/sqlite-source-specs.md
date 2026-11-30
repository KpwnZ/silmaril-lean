# SQLite source contracts

The generator emits scalar C ASTs and Lean result functions for three
definitions in the SQLite 3.54.1 amalgamation. The callable domain is the
exact argument count and mathematical range of each declared C type. The
source observation is the return value and an unchanged caller frame, with
no imports or effects. The raw Lean result functions take mathematical
integers. Use the contract's domain when applying them to C executions.
[Generated definitions][generated] · [Function contract][contract] · [Checked rows][checked]

| C definition | Input domain | Result |
| --- | --- | --- |
| `sqlite3_threadsafe` | No arguments | `1` for this preprocessing profile |
| `validJulianDay` | All signed 64-bit values | `1` for the inclusive interval `[0, 464269060799999]`, otherwise `0` |
| `sqlite3AbsInt32` | All signed 32-bit values | Absolute value, saturating INT_MIN to INT_MAX |

## Source replay and the proof boundary

`source.json` pins the original amalgamation SHA-256, the Clang executable,
the exact command flags, the digest of the transitive include inventory,
the final macro dump digest and the complete preprocessed TU digest. The
include digest is SHA-256 over JSON pairs of the Clang dependency path and
its content digest, sorted by path with compact separators. Clang runs
from the amalgamation directory against the relative name `sqlite3.c`, with
the ambient include-path environment cleared and `LC_ALL=C`, `TZ=UTC` and
`SOURCE_DATE_EPOCH=0`. For each definition, the manifest also pins the
half-open byte span in the original amalgamation beginning at Clang's
first declaration token. The byte spans use macro expansion locations for
declaration tokens introduced by `SQLITE_PRIVATE`.
[Replay manifest][manifest] · [Generator][generator] · [Pinned source][source]

The frontend uses the pinned Clang AST dump from the original source with
those same flags. It reads named by-value formals by declaration identity
and checks the post-promotion operand types. It accepts integer literals,
specified casts and scalar operators, short-circuit conjunction, and a
sequence of conditional early returns followed by a terminal return.
The host emits the typed tree and the readable definition from that same
projection. Constant folding belongs to the generator; Lean proves the
actual exposed definition agrees with evaluation of the full typed tree.
A separate proof relates these trees to the existing Compact C flow
interpreter. [C source rung #5718][c-rung] · [Flow theorem][flow]

The proof starts at the typed Lean AST. Source identity, preprocessing,
Clang's parse and type judgments, and the host's projection to the typed
tree are trusted extraction evidence. GNU C17 on x86-64 SysV LP64 supplies
8-bit bytes, a signed 32-bit `int`, an unsigned 32-bit `unsigned int` and
a signed 64-bit `long long`. The cast `(int)0x80000000` in
`sqlite3AbsInt32` uses Clang's implementation-defined two's-complement
interpretation modulo 2³². Signed negation and signed left shift are
partial in the model. The proof for `sqlite3AbsInt32` shows that negation
is evaluated only after the two early-return guards, and the Julian-day
proof computes the defined closed shift and OR after preprocessing.
For all three functions Lean checks a successful evaluation and a
representable return for every input in the stated domain. An unknown
preprocessor profile stops replay, and a replacement with unknown
definedness needs a successful `Contract.Checked` proof to enter the API.

## Named FunctionBag API

`Spec.view` publishes selected ambient exports as named contracts with
their ABI and effect allowances. Execution uses the supplied bag and its
placement policy. The view lists open import names with
their required symbols, ABIs and effect allowances. It leaves bodies,
wire targets, residuals and site-scoped ingress in the underlying cut.
`Spec.returns_iff` uses the application's entry observation agreement to
relate public named returns to the existing `Run` on the complete cut.
`Spec.linked_obligation_iff` identifies the outstanding imports from
the placed witness's actual binding resolution. A valid cut guarantees
unique names within each inventory.
[Facade definitions][facade] · [Facade theorems][facade-thms] · [FunctionBag design][bag]

The source example publishes `sqlite3_threadsafe` and `validJulianDay`
and proves named agreement against the typed source bag. Its
`sqlite3AbsInt32` member is hidden by the publication selector. These
are analysis API names, including the static C helper `validJulianDay`.
The linked machine example publishes the existing leaf export with its
ABI return-slot read and lists `computeYMD+0x12b:datetimeError` as an
outstanding named obligation. The resolved ingress for the Julian-day
call is internal to the placed link. The named view carries no claim
about unresolved data relocations. [Checked examples][examples] · [Retained bag][retained]

## Assembly to source specification

The stable adapter uses `SqliteJulianDay.Bag.oneMember` and the already
checked `candidate_result`. The latter connects the pinned register IR
to the result denotation over a signed RDI word. The adapter proves that
this denotation equals the generated `validJulianDay` result, which the
source checker relates to the typed C body. `assembly_returns_generated`
preserves paired assembly/IR runs, full RAX, the exact return-slot load,
and unchanged memory under the original `LeafBound` and entry premises.
`linked_edge_returns_generated` carries the result through the relocated
`computeYMD+0x1d` CALL to its continuation. It preserves the ordered stack
store and load, RSP restoration and the memory frame outside the slot.
It covers that call cut only. [Retained object and premises][object] · [Composition][examples]

The typed bundle and DASL routes can use the same final step when a checked
row comes with a certificate for its exact canonical typed body and entry
observation. Establish agreement between that body's return projection and
the `Contract` on its input domain, then transport the existing
assembly-to-IR result through the agreement. The proof uses the existing
retained register IR interface for this row. Provenance for the GCC
retention build and the Clang source profile is recorded independently.
[Typed SQLite bundle #5734][bundle] · [DASL replay #5801][dasl]

## Reproduction

For byte-for-byte frontend replay use Debian trixie amd64 Clang 19.1.7
(`clang-19` and `libclang-common-19-dev` version `1:19.1.7-3+b1`),
`libc6-dev` `2.41-12+deb13u5`, and `linux-libc-dev` `6.12.115-2`.
The manifest verifies every used header by inventory digest even if another
package setup supplies those bytes. The retained object has its own GCC
replay instructions in the assembly guide. The standalone check replays
extraction, rejection probes, a warning-free build and LeanChecker on the
added modules. The scoped `make check` runs the Lean checks and negative
definedness probe without requiring the pinned host Clang installation.

```sh
bash examples/sqlite-source-spec/check.sh
make check CHECK_TARGETS='+Silmaril.Compiler.C.PureSpec.Sqlite.Thms +Silmaril.Semantics.FunctionBag.Spec.Thms +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms'
```

[generated]: ../../Silmaril/Compiler/C/PureSpec/Sqlite/Generated.lean
[contract]: ../../Silmaril/Compiler/C/PureSpec/Defs.lean
[checked]: ../../Silmaril/Compiler/C/PureSpec/Sqlite/Thms.lean
[flow]: ../../Silmaril/Compiler/C/PureSpec/Thms.lean
[manifest]: ../../examples/sqlite-source-spec/source.json
[generator]: ../../examples/sqlite-source-spec/generate.py
[source]: ../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c
[facade]: ../../Silmaril/Semantics/FunctionBag/Spec/Defs.lean
[facade-thms]: ../../Silmaril/Semantics/FunctionBag/Spec/Thms.lean
[examples]: ../../examples/sqlite-source-spec/SqliteSourceSpec/Checks.lean
[bag]: function-bags.md
[retained]: sqlite-datetime-bag.md
[object]: sqlite-datetime-assembly.md#artifact-and-replay
[c-rung]: https://github.com/hiloopai/silmaril-lean/pull/5718
[bundle]: https://github.com/hiloopai/silmaril-lean/pull/5734
[dasl]: https://github.com/hiloopai/silmaril-lean/pull/5801
