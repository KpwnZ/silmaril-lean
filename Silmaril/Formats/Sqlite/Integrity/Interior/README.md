# SQLite interior b-tree pages: a byte-backed layout contract

This topic states what the bytes of a stock SQLite **interior** b-tree page mean,
for table interior pages (type 5) and index interior pages (type 2). It gives an
executable reader and proves the reader exact for that statement. It is a first
slice. It changes no integrity verdict: `Integrity.check` still answers
`unsupported` for any database with an interior page (`PhysicalSupported`).
Connecting the two is planned below.

Reference: SQLite 3.54.1, the amalgamation vendored at
`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c` (SHA-256
`0c657666…ee52`, see the integrity topic README). Line numbers refer to that file.

## What is formalized, and what is not

The statement is about the **page layout**. It does not model the C code that reads
it, and it makes no claim about SQLite's behaviour on inputs outside the layout.

| Layout element | Here | SQLite 3.54.1 |
|---|---|---|
| Header offset: 100 on page 1, else 0 | `headerOffset number` (reused) | `hdrOffset` |
| Page type 5 / 2 | `NodeAt.type`, `kindOfInteriorByte?` | `decodeFlags` (74782) |
| First freeblock, cell count, content start, fragmented bytes | `NodeAt.firstFreeblock`, `.cellCount`, `.contentStart`, `.fragmented`: recorded, not interpreted | `btreeInitPage` (74975) |
| Rightmost child, 4 bytes at header + 8 | `NodeAt.rightChild` | `checkTreePage` (83724) |
| Cell pointer array at header + 12 | `NodeAt.pointers` | `cellOffset = hdrOffset + 8 + childPtrSize` |
| Left child, 4 bytes at the cell | `CellAt.leftChild` | `get4byte(pCell)` (83795) |
| Table interior key: rowid varint, signed 64-bit | `Key.rowid`, `KeyAt .table` | `btreeParseCellPtrNoPayload` (73996), `sqlite3GetVarint` |
| Index interior key: payload-length varint, local payload of length ≤ `maxLocal` | `Key.onPage`, `KeyAt .index` | `btreeParseCellPtrIndex` (74101), `cellSizePtr` (74162) |
| Index payload > `maxLocal` | **typed gap** `Key.spilled length`: only the length is read | `btreeParseCellAdjustSizeForOverflow` (73932) |
| Usable size and reserved tail | Every header, pointer and cell read is a read of `usablePrefix page usableSize`. `NodeAt.reservedTail` records `[usableSize, pageSize)` | `usableSize = pageSize - reserved` |
| `maxLocal` for index pages, `(U-12)*64/255-23` | `LeafKind.index.maxLocal` (reused) | 76198 |

Reused helpers, all in the `Formats` region: `File.View.get?`/`be?`,
`Varint.readNat?`, `File.signed`, and from the integrity topic `usablePrefix`,
`headerOffset`, `LeafKind` and `LeafKind.maxLocal`. There is no separate page
geometry: callers pass the page view, the usable size and the page number. The
integrity topic's `pageView?` and `Header.usableSize` supply them in the decoded
setting.

### Unreadable is not invalid

`read? page usableSize number = none` means only that the page is not an interior
page under this contract (`read?_eq_none_iff`: no `Node` satisfies `NodeAt`). The
cause can be another page type, a varint or payload running past the usable prefix,
or a usable size larger than the page. That is **no claim**, not an `invalid`
verdict. SQLite reads such a cell from its page buffer and reports "Extends off end
of page". This contract never reads the reserved tail as cell bytes.

### Where the reading differs from the C code

- **Index payload-length varint.** `btreeParseCellPtrIndex` and `cellSizePtr`
  (74115–74121) read it into a `u32`, seven bits from each of up to nine bytes.
  `Varint.readNat?` uses all eight bits of a ninth byte and does not truncate.
  The contract therefore requires the varint to take at most eight bytes and
  denote less than `2^32` (`KeyAt .index`). The two readings agree there, and
  every other encoding leaves the page unreadable, with no claim. For example,
  eight `0x80` bytes then `0x85` read as 133 with `readNat?` and as 5 in C. An
  eight-byte encoding of `2^32 + 5` reads as 5 in C. `Examples.lean` checks
  that both give no key here. Stock files use the shortest encoding: one or two
  bytes for any local payload.
- **Table rowid varint.** `sqlite3GetVarint` with nine full bytes, stored as `i64`.
  That is `Varint.readNat?` followed by `File.signed 8`, as on table leaves.
- Cell sizes below four bytes do not arise: an interior cell has its four-byte child
  pointer and at least one varint byte.

## Theorems (`Thms.lean`)

- `read?_eq_some_iff`: `read? page usableSize number = some node ↔ NodeAt page usableSize number node`.
  This is soundness (`NodeAt.of_read?`) and completeness (`NodeAt.read?`) of the
  reader for the contract.
- `readCell?_eq_some_iff`, `readKey?_eq_some_iff`: the same, cell by cell and key
  by key.
- `NodeAt.unique`: a page has at most one interior node. `read?_eq_none_iff`: no
  node exactly when the reader finds none.
- `NodeAt` is decidable through the reader.

`NodeAt` and `KeyAt` restate the layout declaratively over the same primitives
the reader uses (`be?`, `get?`, `Varint.readNat?`, `maxLocal`). Where the reader
iterates with `List.mapM`, they quantify over indices and bytes (`BytesAt`). The
equivalence therefore rules out reader artifacts, but it is **not** evidence that
the layout matches SQLite. `NodeAt` is the trusted statement. It is checked
against the C source by review, and against stock files by the fixtures. The proofs are in
`Silmaril/Proofs/Formats/Sqlite/Integrity/Interior/Read.lean`. Axioms: `propext`,
`Classical.choice` and `Quot.sound` only. There is no `sorry`, `admit`,
`native_decide`, `unsafe` or `implemented_by`.

## Per-page range checks (`Node.Bounded`, `Node.LocalOnly`)

`Node.Bounded usableSize pageCount number` states the per-page checks of
`checkTreePage` that this layout expresses. It is decidable.

| Field | SQLite |
|---|---|
| `contentStart ≤ usableSize` | `btreeComputeFreeSpace`'s `nFree ≤ usableSize` (74923); the assert at 83706 relies on it |
| `offsets`: `contentStart ≤ offset ≤ usableSize - 4` | "Offset %u out of range" (83751) |
| `extents`: cell end ≤ `usableSize`, for cells with a known extent | "Extends off end of page" (83759) |
| `headerSize`: a non-empty local index payload starts with a byte ≥ 2 | "Bad cell header size" (83764). Stock also checks the local part of spilled payloads; that is left to Overflow |
| `children`: every child in `1..pageCount` | `checkRef` "invalid page number" (83450). Child 0 is silently skipped by `checkTreePage`; here it fails `Bounded` |
| `pointerArray`: header + 12 + 2·count ≤ content start | **stricter** than stock. `btreeComputeFreeSpace` (74923) only needs fragmented + content start + freeblock sizes to reach header + 12 + 2·count. This is the same rule as `Leaf.Layout.pointers` |

`Node.LocalOnly` holds when no cell is `spilled`. Not in `Bounded`: the freeblock
chain, the coverage and fragmentation checks ("Multiple uses for byte",
"Fragmentation of %u bytes"), and the `MX_CELL` cell-count bound of `btreeInitPage`.
A spilled cell's extent is the Overflow gap, so `extents` says nothing about it.
The upper bounds in `offsets` and `extents` hold for every node that satisfies
`NodeAt`, because its reads are all of the usable prefix. For such nodes, stock's
"Extends off end of page" shows up as `read? = none`. The bounds are stated for
nodes from other sources.

## Fixtures

Written by SQLite 3.54.1 built from the vendored amalgamation, through ordinary SQL
only (generator in `data/README.md`). Each uses 512-byte pages, no reserved bytes,
a rollback journal and no auto-vacuum.

| File | Pages | SHA-256 | integrity_check | quick_check | Interior pages |
|---|---|---|---|---|---|
| `table-index.db` | 19 | `17b082f5f8ae533fb7d9b07ba759c73820baa3f77fbf96113fc702f59b87dd42` | ok | ok | p2 type 5 (table `t`, 400 rows), p3 type 2 (index `tv`, local keys; holds a freeblock and 2 fragmented bytes) |
| `schema-interior.db` | 55 | `f322be5a8fc6a50fd4c17aa1a4707090f366796fb9df29ac8e5174bd89feff16` | ok | ok | p1 type 5 (`sqlite_schema` with 40 tables), after the 100-byte header |
| `spilled-index.db` | 89 | `76896140bf2db654e6f2377ad6679befd6b2df7a15ba2866a34e347e39f07239` | ok | ok | p2 type 5, p3 type 2 with five 155-byte keys, each `spilled` |

`Examples.lean` checks the reader on these pages with `#guard`. The expected
child pointers, rowid separators and payload lengths were read from the files by a
separate script, not by `read?`. The checks cover:

- kind, children, rowids, content start and the recorded freeblock and fragment
  counts;
- `Bounded` and `LocalOnly`, including a failing `Bounded` when the page count is
  too small;
- index interior payloads decoding as `(v, rowid)` records through `Record.parse?`;
- every child of each root having the root's leaf type;
- leaf pages and page 1 read at offset 0 having no node;
- the usable-prefix boundary, with a usable size of 400 and of 508;
- in-memory keys (never given to SQLite) with a nine-byte length varint and with
  a length of `2^32 + 5`, both unreadable, and a two-byte length of 130 read on
  page.

These are evaluated checks, not kernel proofs. By `read?_eq_some_iff`, every node
they observe satisfies `NodeAt`.

**Not covered by fixtures:** a database with reserved bytes per page. Stock SQLite
sets them only through a file-control call, not through SQL. The reserved-tail
fields are therefore exercised only with an empty tail and with in-memory usable
sizes.

## Checking

```
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Interior.Thms \
  +Silmaril.Formats.Sqlite.Integrity.Interior.Examples
scripts/check-layout.sh
# Regenerate the stock files: see data/README.md, then compare hashes.
```

## Open assumptions and planned slices

- **Trusted readers.** `Varint.readNat?` and `File.View.be?` are trusted, as in
  `Integrity.Layout`. The varint differences from the C code are listed above.
- **Overflow.** A later contract owns the `spilled` gap: the local share (`minLocal`,
  `surplus`), the "Bad cell header size" check on that local part, the overflow
  pointer at `nSize - 4`, and the chain (`checkList`). The spilled length is
  already restricted to encodings where it equals SQLite's `u32`.
- **Traversal** (after this slice): depth at most `BTCURSOR_MAX_DEPTH` (20) and equal
  child depths ("Child page depth differs", 83804); rowid separator semantics from
  `checkTreePage`'s `maxKey`/`keyCanBeEqual` (83770–83775: every key in a cell's left
  subtree is at most the cell's rowid, which is below every key of the subtree to
  its right); and index interior cells
  as index entries. SQLite counts them as rows (`nRow += nCell` for non-intkey pages,
  83713), so index counts and membership must include them.
- **Integration.** Replacing `Page.interior` and the interior `Gap` in the integrity
  model, ownership over all tree pages, and the quick/full profiles. These touch
  shared Integrity modules (`Model`, `Layout`, `Check`, `Decoder`) and wait for #6340.
- **Machine bridges.** `Formats` cannot import `Machine`. Relating this contract to
  the `SqliteVfs` divider-source reads (#5635) and the ordered-chunk leaf
  reconstruction (#5657) belongs in `Machine`, importing this header.
