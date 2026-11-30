# SQLite 3.54.1 ordered getter reads

These seven names add fourteen complete final-ELF symbol extents from the matched
stock GCC and Clang `-O2` x86-64 matrix in [#5510](https://github.com/hiloopai/silmaril-lean/pull/5510).
Addresses below are ELF virtual addresses at zero load bias. Each compiler pair
has the same bytes and instruction stream. The batch has seven distinct bodies
and zero cross-shape reuse credit.

| Symbol | GCC | Clang | Architectural field reads in order | Result |
| --- | ---: | ---: | --- | --- |
| `sqlite3_backup_remaining` | `0x26b50` | `0x17940` | RDI + 60, 4 bytes | Saved `sqlite3_backup.nRemaining` |
| `sqlite3_backup_pagecount` | `0x26b60` | `0x17950` | RDI + 64, 4 bytes | Saved `sqlite3_backup.nPagecount` |
| `sqlite3_db_mutex` | `0x280d0` | `0x22fa0` | RDI + 24, 8 bytes | `sqlite3.mutex` |
| `sqlite3_value_encoding` | `0x26de0` | `0x17f80` | RDI + 22, 1 byte | `sqlite3_value.enc` |
| `sqlite3_vtab_distinct` | `0x27ae0` | `0x20d10` | RDI + 112, 4 bytes | Appended `HiddenIndexInfo.eDistinct` |
| `sqlite3_context_db_handle` | `0x270c0` | `0x19180` | RDI + 0, 8 bytes for `pOut`; then `pOut` + 24, 8 bytes | `sqlite3_value.db` |
| `sqlite3_user_data` | `0x270b0` | `0x19170` | RDI + 8, 8 bytes for `pFunc`; then `pFunc` + 8, 8 bytes | `FuncDef.pUserData` |

A plain RET follows the field reads and adds one eight-byte read at the original
RSP. A dword move writes EAX and clears the upper half of RAX. The backup
counts are observed as the C `int`'s 32 result bits. The byte move zero-extends
`enc` into EAX and thus into RAX. Pointer results are full-width values and
may be null where the C API permits it.

## Entry and caller domain

The machine theorem takes exact executable bytes at an arbitrary common load
bias, a SysV AMD64 entry with RSP congruent to 8 modulo 16, and a fully backed,
readable eight-byte return address. Code, stack advance, and exit stay in
lower-canonical memory. Each object base used for a read must be nonzero.
Each full read span must be lower-canonical, nonwrapping, permitted byte by
byte and backed by the bytes of the named field. For the two dependent queries
the first eight bytes must hold the exact pointer that supplies the second
base. Both spans must hold simultaneously in the same memory. Only a
dereferenced pointer needs a readable pointee. Regions may alias in the machine
model if all entry facts hold simultaneously.

The C use of those results assumes the pinned SQLite layout, valid live
objects and pointer provenance for the entire call.

- Backup takes a live `sqlite3_backup` with a stable saved snapshot and no
  concurrent step or finish affecting it. The reads observe the stored counts
  from the most recent completed step in that snapshot. Current database size
  and cross-call snapshot consistency require facts beyond either getter.
- The mutex query takes a live connection. The field may contain a null
  pointer. The returned value carries no lock ownership.
- The encoding specifies the current saved byte. The public text-encoding
  interpretation applies to a valid TEXT value and lasts for that snapshot.
  SQLite conversions may update it.
- The vtab query takes the SQLite-owned `sqlite3_index_info` supplied for
  `xBestIndex`. The 96-byte public object is followed immediately by the
  `HiddenIndexInfo` allocated by SQLite. Its `eDistinct` member starts 16
  bytes into the appended object. SQLite's documented 0–3 range is a caller
  domain fact. The checked value theorem covers all 32-bit field values.
- The context queries take a live callback context on its invoking thread.
  The first read binds the live `Mem` or `FuncDef` that supplies the second
  field. The theorem returns that field's pointer value.

The matched profiles have `SQLITE_ENABLE_API_ARMOR`, `SQLITE_DEBUG`, and
`SQLITE_OMIT_VIRTUALTABLE` absent and `NDEBUG` defined. The backup, mutex and
context contracts apply to these unarmored bodies. Live-object validity,
allocation provenance, macro choice, LP64 layout, locks and race freedom are
external to the machine theorem. The replay pins the amalgamation and public
header digests and checks the profile macro receipts. Both compilers run the
compile-time `offsetof`, size and appended alignment checks in
[layout.c](layout.c). The pinned amalgamation supplies the allocation and C
header premises. [SQLite C API](https://sqlite.org/c3ref/intro.html) ·
[Pinned amalgamation and header](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100)

## Checked value, trace, and frame

[ReadPlan](../../Silmaril/X86/SqliteGetters/Defs.lean) describes a direct field
read or an ordered chain of qword pointer reads ending in a field read. The
[shared soundness theorem](../../Silmaril/X86/SqliteGetters/Thms.lean) proves
finite execution through the first RET by induction on the plan. Each body has
its own [kernel-checked syntax gate](../../Silmaril/X86/SqliteGetters/Stock35401/Thms.lean)
for the exact canonical encoding and a sufficient field-read count. Both
compilers use the same independently stated [named field specs](../../Silmaril/X86/SqliteGetters/Stock35401/Defs.lean).
The full trace consists of the table's architectural reads and the RET read.
Instruction fetch is checked separately. The exact modeled final state has
the field result in RAX, the return address in RIP and RSP advanced by eight.
Flags, FS base, all other modeled GPRs, and the entire modeled memory are
preserved. The model executes sequentially. The traces do not model
speculation, timing, C object lifetime, or concurrent mutation.

## Strict replay and ledger rows

Use the Debian x86-64 compiler, binutils, headers and Lean toolchain versions
in the [fixture instructions](../sqlite-pure-fixture/README.md). Run these commands
from the repository root.

```sh
scratch=$(mktemp -d)
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/fixture"
python3 -B tools/sqlite-getters-batch-d/replay.py "$scratch/build" "$scratch/batch-d"
```

The batch driver also accepts an existing fixture build directory containing
the two stock ELFs, their `macros.txt` files, and `3.54.1/source`. It checks
the independently pinned full ELF digests, extracts the complete static
symbol extents, checks the file-backed executable mappings and relocation
exclusion, and cross-checks GNU and LLVM instruction boundaries. The host
compares the reconstructed rows to [records.json](records.json) and verifies
that the checked-in Lean table encodes those exact rows. Host negatives cover
changed record bytes, a changed profile, a lowered read count, a changed ELF
byte, and substituted compiler input. The kernel checks each altered body and
insufficient read count is rejected and proves that a second span outside
bounds or unreadable cannot satisfy either dependent domain. It then replays
the contracts, exact row theorems and negatives with LeanChecker and checks
their transitive axiom reports. These contracts are universal over entry
states meeting the premises.

The standalone manifest uses schema `sqlite-getters-batch-d/v1`.
`checked-records.json` is emitted only after strict comparison and kernel
replay. It is the handoff for [the ledger](https://github.com/hiloopai/silmaril-lean/pull/6359).
The row identity is the stock profile and exact static symbol name, with the
full ELF and body digests and the named Lean theorem. The seven pairs add
fourteen linked entries, seven distinct bodies and seven instruction streams.
