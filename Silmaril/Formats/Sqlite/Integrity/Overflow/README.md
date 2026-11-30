# SQLite spilled payloads: local split and overflow chains

This topic states, byte for byte, how a b-tree cell's payload spills onto
overflow pages. It gives an executable reader proved exact for that
statement. It stands apart from the rest of `Integrity`: it imports only
`Integrity/Model/Defs.lean` (for `LeafKind` and `Header`) and the shared
varint reader. It changes no existing module. `Integrity/README.md` still
describes the main slice, where spilled cells are `unsupported`. The
"Composition contract" below says how a later change can plug this in.

## Pinned references

- SQLite 3.54.1 amalgamation
  `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`
  (SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`,
  as in `corpus/sqlite/upstream.sha256`). Its Fossil check-in is
  [`555e07ef33f69a09…`](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
  The line numbers below refer to that file.
- The file format document, §1.6
  [B-tree Pages](https://www.sqlite.org/fileformat2.html#b_tree_pages)
  (payload, local split, overflow pages) and §1.7
  [Cell Payload Overflow Pages](https://www.sqlite.org/fileformat2.html#ovflpgs).
  Where the web text and the pinned source could differ, the source governs.

| SQLite (3.54.1)                                                  | Line          | Here |
|------------------------------------------------------------------|---------------|------|
| `maxLocal`, `minLocal`, `maxLeaf`, `minLeaf`                     | 76198–76201   | `PayloadKind.maxLocal`, `minLocal` |
| `btreeInitPage`: leaf tables use `maxLeaf`; index leaf and interior use `maxLocal` | 74797–74829 | `PayloadKind`, `CellForm.kind` |
| `btreePayloadToLocal` / `btreeParseCellAdjustSizeForOverflow`    | 73967–73980, 73932–73961 | `localSize` |
| `checkTreePage`: `nPage`, first link at `nSize - 4`              | 83781–83790   | `overflowPages`, `PayloadAt.spill` |
| `checkTreePage`: "Extends off end of page" (`pc + nSize > usableSize`) | 83758  | `PayloadAt.*.fits` |
| `checkList(…, isFreeList = 0, …)`: follow links to 0, count `N`  | 83496–83560   | `ChainAt` |
| `checkRef`: "invalid page number", "2nd reference"               | 83448–83456   | `InRange`; `chainAt_nodup` within one chain |

## What is stated (`Defs.lean`)

- **Local split.** `localSize kind usable length` is `length` when
  `length ≤ maxLocal`. Otherwise it is
  `surplus = minLocal + (length - minLocal) % (usable - 4)` when that is at
  most `maxLocal`, and `minLocal` when it is not. `maxLocal` is
  `usable - 35` for table leaves. For index leaf and interior cells it is
  `(usable - 12) * 64 / 255 - 23`. `minLocal` is
  `(usable - 12) * 32 / 255 - 23` for all three.
- **`ChainAt file g page remaining pages bytes`.** This is an inductive
  statement. Each visited page:
  - is in `1..pageCount` and wholly in the file;
  - has a four-byte big-endian next link at offset 0;
  - is the last page exactly when `remaining ≤ usable - 4`, and then its
    link must be 0 and it yields the first `remaining` bytes at offset 4;
  - otherwise yields all `usable - 4` bytes at offset 4 and continues at the
    link, which must itself be in range, hence nonzero.

  Every read is in `[4, usable)` of an overflow page, so the reserved tail is
  never read.
- **`PayloadAt file g page kind payloadAt length payload`.**
  - An inline payload lies in `[payloadAt, payloadAt + length) ⊆ [0, usable)`.
  - A spilled one keeps `localSize` bytes there, followed by a four-byte
    first-page number, all inside `[0, usable)`. The rest comes from
    `ChainAt` for exactly `length - localSize` bytes.
  - `payload` gives the bytes, the overflow pages consumed (in order) and
    `stop`, the page offset just past the cell's on-page bytes.
- **Readers.** `readChain?` has explicit fuel. `readPayload?` passes
  `overflowPages` as the fuel. `payloadSite?` reads the payload length and
  offset for the three cell forms with `Varint.readNat?`. `readCell?`
  composes the two, ungated. `classifyCell` is the gated cell-level entry
  point: `payloadSite?`, then `classify`. `payloadSite?` itself has no
  theorem. It is trusted glue, checked only by the fixtures.
  `readCell?_eq_some_iff` and `classifyCell_*_iff` relate the composition to
  `PayloadAt` and the gate.
- **Verdicts.** `classify` returns:
  - `admitted payload` when the input is supported and meets `PayloadAt`;
  - `invalid` when the input is supported and no payload meets it;
  - `unsupported gap` when the input is outside support (`Gap.geometry`:
    fewer than 480 usable bytes, or a reserved tail larger than the page;
    `Gap.length`: a payload length of `2^31` or more).

  `unsupported` claims nothing and is never a disguised `invalid`.

## What is proved (`Thms.lean`, proofs in `Silmaril/Proofs/Formats/Sqlite/Integrity/Overflow.lean`)

- Soundness: `readChain?_sound`, and `readPayload?_eq_some_iff` (→).
- Completeness for every witness, not only stock-written ones:
  `readChain?_complete` for any fuel of at least the chain's length, and
  `readPayload?_eq_some_iff` (←) when `0 < usable - 4`.
- Bounded termination:
  - `readChain?` recurses on its fuel.
  - `chainAt_length` shows a chain has exactly
    `(remaining + usable - 5) / (usable - 4)` pages. That is `checkList`'s `N`.
  - `payloadAt_pages_length` restates this as `overflowPages`.
  - `chainAt_length_le_pageCount` bounds the chain by `pageCount`.
- Structural chain invariants:
  - `chainAt_pages_eq`: the pages visited depend only on the first page.
    Each link decides whether its page is the last.
  - `chainAt_nodup`: hence no page repeats, since a repeat would cycle
    without reaching a zero link.
  - `chainAt_range`: every page is in range.
  - `chainAt_unique` and `payloadAt_unique`: the reconstruction is a function.
  - `chainAt_bytes_length` and `payloadAt_bytes_length`: the reconstructed
    payload has exactly `length` bytes.
- Local split (`localSize_cases`, `minLocal_le_localSize`,
  `localSize_le_maxLocal`, `minLocal_le_maxLocal`):
  - a spilled payload keeps between `minLocal` and `maxLocal` bytes;
  - in the surplus case the spilled part is a multiple of `usable - 4`, so
    the last overflow page is full;
  - otherwise it keeps exactly `minLocal`.
- `payloadAt_stop`: the cell's on-page bytes end inside `[0, usable)`.
- `classify_admitted_iff`, `classify_invalid_iff`, `classify_unsupported_iff`.
- Per cell: `classifyCell_admitted_iff`, `classifyCell_invalid_iff`,
  `classifyCell_unsupported_iff` and `classifyCell_eq_none_iff`. A verdict is
  given exactly when `payloadSite?` reads a site, and it is that site's
  `classify` verdict. `readCell?_eq_some_iff` covers the ungated reader when
  `0 < usable - 4`.
- `maxLocal_ofLeafKind`: the bounds agree with the main slice's
  `LeafKind.maxLocal`.

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`). There is no `sorry`, `axiom`, `native_decide`, `unsafe` or
`implemented_by`.

## Formalized layout, not C semantics

This is a statement about bytes and its reader. It does not model the C code
that reads them: `accessPayload`, the pager and page cache, `u16`/`u32`/`int`
arithmetic, `CORRUPT_DB` paths, or error-message order. The support gate
excludes the inputs on which these could differ: payload lengths of `2^31`
or more (SQLite never writes above `SQLITE_MAX_LENGTH ≤ 2^31 - 1`) and
geometry SQLite does not open. No claim of pragma equivalence is made.

## Where this differs from stock `integrity_check`

- **Same.** Stock and this statement agree on:
  - the local size;
  - the expected page count `N`;
  - in-range page numbers;
  - an exact count with a zero link on the last page (`checkList` keeps
    following nonzero links and reports a length mismatch);
  - the cell's on-page end inside `usableSize`.
- **Per chain, not global.** Stock marks every referenced page in one
  bitmap (`checkRef`). "2nd reference" then covers chain-to-chain,
  chain-to-tree and chain-to-freelist sharing, and "never used" covers
  pages nothing reaches. Here only sharing within one chain is excluded,
  and that is derived (`chainAt_nodup`), not checked. The rest is the global
  ownership rule's job (see the contract below), as is the lock-byte page,
  which stock pre-marks.
- **Stricter.** An in-range page that lies beyond the end of the file is
  `invalid` here. Stock's pager would supply a zeroed page. The main slice's
  mandatory `GeometryValid` already requires every header page to be in the
  file, so after composition the two coincide.
- **Not checked, as in stock.** The bytes of the last overflow page past the
  payload, and the content bytes generally, are unconstrained. So is any
  structure inside the payload: record framing is the caller's job, on
  `payload.bytes`.
- **Not modelled.** Auto-vacuum pointer-map entries
  (`checkPtrmap(…, PTRMAP_OVERFLOW1/2, …)`, 83787, 83547). An admitted payload
  in an auto-vacuum database says nothing about its pointer map. The caller
  must exclude auto-vacuum, as the main slice's `PhysicalSupported` already
  does.

## Unsupported and open assumptions

- `Gap.geometry` and `Gap.length` as above.
- **Payload-length varint.** `payloadSite?` uses the shared
  `Varint.readNat?`, the same trusted record boundary as `Integrity/Layout`.
  Stock's cell parsers (`btreeParseCellPtr`, `btreeParseCellPtrIndex`,
  74034–74041 and 74113–74120) shift every one of up to nine bytes in by 7
  bits, into a `u32`. The varint reader takes all 8 bits of a ninth byte and
  does not wrap.
  - Up to eight bytes, the two agree below `2^32`. Above that, stock wraps
    and this reader gives a length of `2^31` or more, which is
    `Gap.length`, so nothing is judged.
  - A nine-byte encoding of the payload length is read differently. For
    example, `80 80 80 80 80 80 80 81 05` is 133 in stock and 261 here.
    Canonical nine-byte encodings are at least `2^56` (`Gap.length`).
    Non-canonical ones that encode a small value are therefore misread
    here. SQLite does not write them. This is an open assumption of the
    trusted boundary, not modelled.
- **Cell forms.** Table interior cells (type 5) carry no payload and are
  out of this topic's scope. Interior-page traversal, child pointers and key
  order are not here: they belong to the separate `Integrity/Interior` work,
  which this topic does not import.

## Composition contract (for a later integration)

The inputs a caller supplies:

- `file`: the whole database file as a view;
- `g = Geometry.ofHeader header`;
- `page`: the b-tree page (or its usable prefix);
- the form and kind from the page-type byte (13 → `tableLeaf`,
  10 → `indexLeaf`, 2 → `indexInterior`);
- `(length, payloadAt)` from `payloadSite?` on the usable prefix, or simply
  `classifyCell` on the cell offset.

The outputs, and what consumes them:

1. `payload.bytes` replaces the on-page slice given to `Record.parse?`, so
   spilled cells get framing and values like local ones.
2. `max 4 (payload.stop - offset)` is the cell's on-page size for the
   layout's extent, overlap and fragment checks. The main slice's
   `Layout.cellAt` now gives spilled cells size 0.
3. `payload.pages` from every cell, together with the b-tree pages (and
   freelist pages, once supported), must be a permutation of `1..pageCount`
   minus the lock-byte page. That is the global "2nd reference" and "never
   used" rule.
   - Stock pre-marks `PENDING_BYTE_PAGE` as referenced when it is at most
     the page count (`sqlite3.c` 83990–83991). So nothing may own it: a
     chain through it is a "2nd reference". It is also never reported as
     unused (84045–84060).
   - The rule therefore removes `PENDING_BYTE_PAGE` (page
     `2^30 / pageSize + 1` by default) whenever it is `≤ pageCount`, so files
     of `2^30` bytes or more are covered.
   - Auto-vacuum pointer-map pages, which "never used" also skips, are
     outside the rule because the caller's gate excludes auto-vacuum.
   Each list is already duplicate-free and in range (`payloadAt_pages`), so
   the rule needs only cross-list disjointness and coverage. The fixtures
   evaluate exactly this rule on stock files.
4. The main slice's support gate `payloadLength ≤ maxLocal` can then be
   dropped for supported geometry, and `classify`'s `invalid` becomes a
   physical failure.

None of this changes `Integrity/Layout`, `Decoder`, `Check` or `README.md`
now.

## Fixtures (`Examples.lean`, `data/`)

`data/overflow-table.db` and `data/overflow-index.db` are stock files written
by the pinned 3.54.1 shell through ordinary SQL. `data/README.md` has the
generator, hashes and native verdicts (`integrity_check` and `quick_check`
both `ok`). `Examples.lean` walks every b-tree page with an untrusted walker
and checks:

- every payload-bearing cell (table leaf, index leaf, index interior) is
  `admitted`;
- the reconstructed records decode to exactly the inserted values;
- the index interior cells spill;
- b-tree pages plus consumed overflow pages are exactly `1..pageCount`.

The split arithmetic for the fixture's lengths is kernel-checked
(`decide`). These are evaluated `#guard`s otherwise. No file is edited or
mutated, and no invalid or adversarial case is constructed.

Build: `lake build --wfail Silmaril.Formats.Sqlite.Integrity.Overflow.Thms Silmaril.Formats.Sqlite.Integrity.Overflow.Examples`.
