# SQLite 3.54.1 diagnostic predicates

This receipt set covers four static C function names in the pinned diagnostic
GCC and Clang `-O2 -fno-inline` shared libraries. Each row is a local
`STT_FUNC` from the final unstripped `ET_DYN` file. Each compiler's instruction
listing is admitted separately, and both listings for a function use the
same theorem to reach the generated C result. [Final ELF rows][rows] ·
[Instruction listings][syntax] · [C result proofs][results]

| Symbol | GCC entry / bytes / max retirements | Clang entry / bytes / max retirements | Return value |
| --- | --- | --- | --- |
| `isFatalError` | `0x112a0` / 19 / 8 | `0x121a0` / 20 / 9 | 0 for `SQLITE_OK`, `SQLITE_BUSY` or `SQLITE_LOCKED`; 1 otherwise |
| `allowedOp` | `0x14250` / 38 / 14 | `0x87770` / 40 / 15 | 1 for the signed `TK_EQ..TK_GE` interval or `TK_IN`, `TK_ISNULL`, `TK_IS`; 0 otherwise |
| `operatorMask` | `0x14280` / 43 / 10 | `0x87830` / 45 / 11 | `WO_IN`, `WO_ISNULL`, `WO_IS`, or `WO_EQ << (op - TK_EQ)` on the eight tokens admitted by `allowedOp` |
| `countLeadingZeros` | `0x19350` / 8 / 3 | `0x1ee70` / 8 / 3 | Number of leading zero bits for `1 ≤ m < 2^64` |

The two predicate contracts cover all 32-bit EDI values and observe EAX.
`MaskCorrect` observes AX, the value of the returned `u16`. The caller supplies
the load bias, an executable mapping of the exact extent, nonwrapping
lower-canonical code and stack spans, SysV entry stack alignment, and a
readable eight-byte little-endian return slot containing a lower-canonical
address. `FirstReturn` follows the exact Open9 decode and steps up to the
first near RET. Only RET reads data, at the original RSP. The returned
state has the original memory and FS base, RIP from that slot and RSP plus
eight. The GCC mask certificate and both predicate certificates preserve
GPRs outside RAX, RCX, RDX and RSP. The Clang mask certificate preserves
GPRs outside RAX, RCX, RDI and RSP. These three contracts allow arbitrary
entry flags and high halves of RDI. `ClzCorrect` takes the full nonzero RDI,
observes EAX, and preserves all GPRs other than RAX and the RET update to RSP.
It allows arbitrary entry flags and retires exactly three instructions.
[Predicate machine contract][contract] · [Mask and CLZ machine contracts][syntax]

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
form. For `operatorMask`, the extractor compares the expanded definition
and the `u16` typedef from both drivers. It verifies a local assignment on
each branch, then projects the assignments as a lazy typed selection bound
to the local read. The AST retains the signed `int` subtraction and shift,
and the explicit or implicit conversion to `unsigned short` for each
assignment. Clang supplies the operand and conversion types. The pinned
profiles check the C17 LP64 widths.

The generated mask contract takes its domain from the original
`assert(allowedOp(op))`. The checked source interpreter reads initialized
bindings of their declared types, checks signed subtraction, shift count
and signed shift range, and narrows modulo 2^16. The source proof evaluates
the entire eight-token domain, including all five shift counts 0 through
4, and proves that every result fits `u16`. Probes cover missing assignment,
self-initialization reads, unsupported promotion and non-inert discards,
as well as an excluded token, excessive shift count, overflow and narrowing.

For `countLeadingZeros`, both diagnostic preprocessors select the
`__builtin_clzll` branch with `SQLITE_DISABLE_INTRINSIC` absent. The replay
compares the expanded function and `u64` typedef chain and checks the
eight-byte `unsigned long long` width. Clang projects the direct builtin
call as a typed `u64 → i32` expression. The contract checks scalar
representability and excludes zero. The source interpreter reports
undefined behavior on zero, and the checked proof covers every input in
the stated domain. Its readable result is `63 - floor(log₂ m)`.
Preprocessing, parsing, typed projection and the ELF profile joins are host
evidence. Lean starts from the projected typed tree and exact instruction
bytes under the executable mapping and return-slot premises.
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

The GCC mask stream computes the count with `LEA ECX,[RDI-54]` and uses
`CMOVE` for the `TK_ISNULL` result. Clang adds `-54` to DIL, moves EDI
to ECX and uses `SETcc`, a fixed shift and `CMOVNE` on the lower-token
path. Both high-token paths decode `SHL EAX,CL` and use one result lemma.
The syntax gate rejects altered shift and byte-register encodings and a
cross-image listing. One agreement theorem connects both validated machine
results to the generated C result on the same domain. [C result proofs][results]

The two `countLeadingZeros` extents have the same eight bytes for
`BSR RAX,RDI`, `XOR EAX,63` and `RET`. Each has independent host ELF and Open9
syntax checks. Open9 stops at BSR for zero, leaving the destination
undefined. For nonzero RDI, the BSR index is `floor(log₂ m)` and lies in
`0..63`, so XOR with 63 yields the generated subtraction. This contributes
one linked C name with two exact extents and zero different-stream pairs.
The probes reject zero at the C domain and at BSR, altered instruction
bytes in each ELF, and altered profile metadata.
[Receipt manifest][rows] · [C result proofs][results]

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

[rows]: records.json
[source-pins]: source.json
[generated]: ../../Silmaril/Compiler/C/PureSpec/Sqlite/DiagnosticPredicates/Generated.lean
[syntax]: ../../Silmaril/Elf/Corpus/SqliteDiagnosticPredicates/Defs.lean
[results]: DiagnosticPredicateResults.lean
[contract]: ../../Silmaril/Elf/Corpus/SqliteDiagnosticB/Defs.lean
[replay]: replay.py
[machine]: ../../Silmaril/Proofs/Elf/Corpus/SqliteDiagnosticPredicates/Execution.lean
[fixture]: ../sqlite-pure-fixture/README.md
