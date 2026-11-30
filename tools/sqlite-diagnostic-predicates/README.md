# SQLite 3.54.1 diagnostic predicates

This tranche covers two new static C function names in the pinned diagnostic
GCC and Clang `-O2 -fno-inline` shared libraries. Each row is a local
`STT_FUNC` from the final unstripped `ET_DYN` file. Each compiler's instruction
listing is admitted separately, and both listings for a function use the
same theorem to reach the generated C result. [Final ELF rows][rows] ·
[Instruction listings][syntax] · [C result proofs][results]

| Symbol | GCC entry / bytes / max retirements | Clang entry / bytes / max retirements | EAX result |
| --- | --- | --- | --- |
| `isFatalError` | `0x112a0` / 19 / 8 | `0x121a0` / 20 / 9 | 0 for `SQLITE_OK`, `SQLITE_BUSY` or `SQLITE_LOCKED`; 1 otherwise |
| `allowedOp` | `0x14250` / 38 / 14 | `0x87770` / 40 / 15 | 1 for the signed `TK_EQ..TK_GE` interval or `TK_IN`, `TK_ISNULL`, `TK_IS`; 0 otherwise |

The `Correct` contract covers all 32-bit EDI values. The caller supplies
the load bias, an executable mapping of the exact extent, nonwrapping
lower-canonical code and stack spans, SysV entry stack alignment, and a
readable eight-byte little-endian return slot containing a lower-canonical
address. `FirstReturn` follows the exact Open9 decode and steps up to the
first near RET. Only RET reads data, at the original RSP. The returned
state has the original memory and FS base, RIP from that slot, RSP plus
eight, and the original GPRs except RAX, RCX, RDX and RSP. The result
observes low EAX. Entry flags and the high half of RDI are arbitrary.
[Machine contract][contract]

## Source and syntax

The source extractor checks pinned GCC and Clang drivers, diagnostic flags,
headers, macro dumps, preprocessed translation units, the original
amalgamation hash and declaration byte spans. It compares the preprocessed
definitions from both drivers and checks the typed Clang projections against
the original declaration and the common preprocessed definition.
`ALWAYS(X)` expands to `(X)`, and `NDEBUG` turns the seven `allowedOp`
assertions into `(void)0`. Extraction accepts only that typed inert discard.
SQLite's result codes and the parser token numbers are C preprocessor
macros in this amalgamation. The replay checks their values explicitly.
C `!=` and short-circuit `||` lower into the existing typed equality and
short-circuit AND nodes. The generated readable result keeps their logical
form. The Lean source proof starts at the projected typed tree.
[Source pins][source-pins] · [Generated definitions][generated]

The ELF gate verifies full file hashes, executable segment and symbol-table
extents, absence of intersecting dynamic relocations, and uniqueness of
the body within each artifact. GNU binutils and LLVM must agree on the
instruction boundaries and bytes. Host rejection probes mutate bytes,
swap profile digests and alter the recorded recipe while retaining the
same extents. The kernel listing gate checks the ABI, entry offset and
relocations and decodes each instruction in the contiguous slice before
the execution proofs use it. It handles ordinary calls through the
readable RET-slot premise. In the GCC `isFatalError` body the unsigned
two-value range check and byte writes are combined with AND. Clang
branches on the first two codes and uses `SETne` for the third.
`allowedOp` uses signed branches in both images. GCC recognizes the
adjacent values using biased unsigned order, while Clang masks bit zero.
The proofs observe the correct byte after each of the two `SETcc` values
has been joined. [Replay][replay] · [Machine execution proofs][machine]

## Replay

Use the pinned [fixture toolchain][fixture] on Linux x86-64. The diagnostic
ELF hashes match with Debian GCC 14.2.0-19, Clang/LLVM 19.1.7-3+b1,
binutils 2.44-3, Linux headers 6.12.115-2 and glibc 2.41-12+deb13u4.
The matrix rebuild includes the diagnostic pair in `no-inline/`.

```sh
scratch=$(mktemp -d)
git fetch origin 44cd86269f54efd2f34fc014b0ca02d03bee5c31
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py "$scratch/build" "$scratch/census"
python3 -B tools/sqlite-diagnostic-predicates/replay.py "$scratch/build" "$scratch/proofs"
```

The second command repeats the final-ELF joins and typed extraction and runs
the warning-strict Lean build, transitive axiom audit and kernel replay.
`replay.py --lean-only` runs the Lean steps on committed evidence and is
part of scoped `make check`.

## Remaining census rows

1. `countLeadingZeros` has exact eight-byte GCC and Clang extents at
   `0x19350` and `0x1ee70` using `BSR RAX,RDI; XOR EAX,63; RET`.
   Open9 models BSR64 for nonzero inputs. A follow-up needs the
   `__builtin_clzll` source extraction and a shared nonzero-domain result
   theorem. The current pure C frontend rejects the builtin call.
2. `operatorMask` has exact 43-byte GCC and 45-byte Clang extents at
   `0x14280` and `0x87830`. The C function uses an assigned `u16` local
   and nested control flow. A result theorem on the intended `allowedOp`
   domain needs typed assignment, the narrowing cast, and the signed
   `2 << (op - TK_EQ)` proof for counts 0 through 4. The assembly adds a
   CL-count shift and a conditional move. The Clang path also writes DIL,
   so its frame must permit a caller-saved RDI clobber.

The JSON includes both deferred symbol pairs as census evidence without
proof coverage. The four verified rows provide artifact and body digests,
table and symbol indices, section, file offset, linked address, size, and
certificate names for the separate [receipt ledger PR][ledger].

[rows]: records.json
[source-pins]: source.json
[generated]: ../../Silmaril/Compiler/C/PureSpec/Sqlite/DiagnosticPredicates/Generated.lean
[syntax]: ../../Silmaril/Elf/Corpus/SqliteDiagnosticPredicates/Defs.lean
[results]: DiagnosticPredicateResults.lean
[contract]: ../../Silmaril/Elf/Corpus/SqliteDiagnosticB/Defs.lean
[replay]: replay.py
[machine]: ../../Silmaril/Proofs/Elf/Corpus/SqliteDiagnosticPredicates/Execution.lean
[fixture]: ../sqlite-pure-fixture/README.md
[ledger]: https://github.com/hiloopai/silmaril-lean/pull/6359
