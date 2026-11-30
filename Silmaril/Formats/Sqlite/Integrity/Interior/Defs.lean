module
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs

/-! # Interior b-tree pages: a byte-backed layout contract

This module states what the bytes of a stock SQLite interior b-tree page mean,
for table interior pages (type 5) and index interior pages (type 2), and gives
an executable reader. `Interior/Thms.lean` proves that the reader returns a
node exactly when the node satisfies the contract (`read?_eq_some_iff`), so the
contract has at most one witness per page.

The statement (`NodeAt`) is a declarative restatement over the same
primitives the reader (`read?`) uses: `File.View.get?` and `be?`, the varint
reader `Varint.readNat?`, and, from the integrity topic, `usablePrefix`,
`headerOffset`, `LeafKind`, its `interiorTypeByte` and the index `maxLocal`.
Where the reader iterates (`List.mapM` over the pointer array and the payload),
the statement quantifies over indices and bytes. So the equivalence theorem
rules out reader artifacts; it is not evidence that the layout matches SQLite.
`NodeAt` itself is the trusted statement, checked against the C source by
review and against stock files by the fixtures.

What is formalized here is the page layout, not SQLite's C behaviour:

* **Header.** The twelve-byte interior header at `headerOffset number` (100
  on page 1, 0 elsewhere): page type, first freeblock, cell count, content
  start, fragmented-byte count and the four-byte rightmost child.
* **Cells.** Each cell pointer in order, and each cell at its pointer: the
  four-byte left child, then for a table page the rowid varint
  (`btreeParseCellPtrNoPayload`), and for an index page the payload-length
  varint (`btreeParseCellPtrIndex`) followed, when the payload is at most
  `maxLocal`, by that many local payload bytes. The length varint must take at
  most eight bytes and denote less than `2^32`; there SQLite's `u32`,
  seven-bits-per-byte reading and `Varint.readNat?` agree. Other encodings are
  unreadable here (no claim).
* **Spilled index payloads** (`payloadLength > maxLocal`) are a typed gap,
  `Key.spilled`: the length is read, and nothing after it. The local share,
  the overflow page pointer and the cell's extent belong to a later Overflow
  contract.
* **Usable prefix.** Every header, pointer and cell read is a read of the
  usable prefix, so a cell running into the reserved tail is unreadable here
  (`read?` is `none`), never read from it. The reserved tail is recorded byte
  for byte.

Nothing here follows a child pointer or a freeblock chain, compares keys
across pages, or relates an index interior entry to table rows. `Bounded`
states the per-page range checks of `checkTreePage` that this layout can
express. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Interior

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

/-- What an interior cell holds after its left-child pointer. -/
inductive Key where
  /-- A table interior cell's integer key, the rowid varint read as a signed
  64-bit integer, as `sqlite3GetVarint` stores it into `CellInfo.nKey`. -/
  | rowid (value : Int64)
  /-- An index interior cell whose payload of `payload.length ≤ maxLocal`
  bytes lies entirely on the page. -/
  | onPage (payload : List UInt8)
  /-- An index interior cell whose payload of `payloadLength > maxLocal` bytes
  spills to overflow pages. Only the length is read. -/
  | spilled (payloadLength : Nat)
  deriving DecidableEq, Repr

/-- A decoded interior cell. `offset` is its cell pointer and `keyEnd` the page
offset just after its key varint (the payload start on index pages). -/
structure Cell where
  offset : Nat
  leftChild : Nat
  keyEnd : Nat
  key : Key
  deriving DecidableEq, Repr

/-- The page offset just past the cell, when the layout determines it: after
the rowid varint, or after the local payload. A spilled cell's extent depends
on the overflow split and is left to the Overflow contract. -/
def Cell.stop? (cell : Cell) : Option Nat :=
  match cell.key with
  | .rowid _ => some cell.keyEnd
  | .onPage payload => some (cell.keyEnd + payload.length)
  | .spilled _ => none

/-- A decoded interior page. `reservedTail` holds the page's bytes in
`[usableSize, pageSize)`. -/
structure Node where
  kind : LeafKind
  firstFreeblock : Nat
  contentStartField : Nat
  fragmented : Nat
  rightChild : Nat
  cells : List Cell
  reservedTail : List UInt8
  deriving DecidableEq, Repr

/-- The child page numbers in key order: each cell's left child, then the
rightmost child. -/
def Node.children (node : Node) : List Nat :=
  node.cells.map (·.leftChild) ++ [node.rightChild]

/-- An index key's local payload. -/
def Key.payload? : Key → Option (List UInt8)
  | .onPage payload => some payload
  | _ => none

/-! ## The layout contract -/

/-- `bytes` are the bytes of `view` from `start`, each present. -/
def BytesAt (view : File.View) (start : Nat) (bytes : List UInt8) : Prop :=
  ∀ i (h : i < bytes.length), view.get? (start + i) = some bytes[i]

/-- The key that starts at `start` and whose varint ends at `keyEnd`.

A table key is the rowid varint. An index key is the payload-length varint,
of at most eight bytes and a value below `2^32` (where it agrees with
`btreeParseCellPtrIndex`'s `u32` reading); when the length is at most
`maxLocal` the payload bytes follow it on the page, otherwise the key is the
`spilled` gap. -/
def KeyAt (usable : File.View) (usableSize : Nat) :
    LeafKind → Nat → Nat → Key → Prop
  | .table, start, keyEnd, key =>
    ∃ raw, Varint.readNat? usable start = some (raw, keyEnd) ∧
      key = .rowid (Int64.ofInt (File.signed 8 raw))
  | .index, start, keyEnd, key =>
    ∃ length, Varint.readNat? usable start = some (length, keyEnd) ∧
      keyEnd ≤ start + 8 ∧ length < 2 ^ 32 ∧
      ((length ≤ LeafKind.index.maxLocal usableSize ∧
          ∃ payload, key = .onPage payload ∧ payload.length = length ∧
            BytesAt usable keyEnd payload) ∨
        (LeafKind.index.maxLocal usableSize < length ∧ key = .spilled length))

/-- A cell's meaning in the usable prefix: the four-byte left child at its
offset, then its key. -/
structure CellAt (usable : File.View) (usableSize : Nat) (kind : LeafKind) (cell : Cell) :
    Prop where
  leftChild : usable.be? cell.offset 4 = some cell.leftChild
  key : KeyAt usable usableSize kind (cell.offset + 4) cell.keyEnd cell.key

/-- An interior page's meaning in its bytes. `page` is the whole page and
`number` its page number, which fixes the header offset. All header, pointer
and cell reads are of the usable prefix. -/
structure NodeAt (page : File.View) (usableSize number : Nat) (node : Node) : Prop where
  usable : usableSize ≤ page.length
  type : (usablePrefix page usableSize).get? (headerOffset number) =
    some (UInt8.ofNat node.kind.interiorTypeByte)
  firstFreeblock :
    (usablePrefix page usableSize).be? (headerOffset number + 1) 2 = some node.firstFreeblock
  cellCount :
    (usablePrefix page usableSize).be? (headerOffset number + 3) 2 = some node.cells.length
  contentStart :
    (usablePrefix page usableSize).be? (headerOffset number + 5) 2 = some node.contentStartField
  fragmented :
    (usablePrefix page usableSize).be? (headerOffset number + 7) 1 = some node.fragmented
  rightChild :
    (usablePrefix page usableSize).be? (headerOffset number + 8) 4 = some node.rightChild
  pointers : ∀ i (h : i < node.cells.length),
    (usablePrefix page usableSize).be? (headerOffset number + 12 + 2 * i) 2 =
      some node.cells[i].offset
  cells : ∀ cell ∈ node.cells, CellAt (usablePrefix page usableSize) usableSize node.kind cell
  reservedTail : node.reservedTail =
    (List.range' usableSize (page.length - usableSize)).filterMap page.get?

/-! ## The reader -/

/-- The b-tree kind of an interior page-type byte. -/
def kindOfInteriorByte? : Nat → Option LeafKind
  | 5 => some .table
  | 2 => some .index
  | _ => none

/-- Read the key starting at `start`: its varint end and the key. -/
def readKey? (usable : File.View) (usableSize : Nat) : LeafKind → Nat → Option (Nat × Key)
  | .table, start => do
    let (raw, keyEnd) ← Varint.readNat? usable start
    pure (keyEnd, .rowid (Int64.ofInt (File.signed 8 raw)))
  | .index, start => do
    let (length, keyEnd) ← Varint.readNat? usable start
    if ¬ (keyEnd ≤ start + 8 ∧ length < 2 ^ 32) then none
    else if length ≤ LeafKind.index.maxLocal usableSize then
      let payload ← (List.range length).mapM fun i => usable.get? (keyEnd + i)
      pure (keyEnd, .onPage payload)
    else pure (keyEnd, .spilled length)

/-- Read the cell at `offset`. -/
def readCell? (usable : File.View) (usableSize : Nat) (kind : LeafKind) (offset : Nat) :
    Option Cell := do
  let leftChild ← usable.be? offset 4
  let (keyEnd, key) ← readKey? usable usableSize kind (offset + 4)
  pure ⟨offset, leftChild, keyEnd, key⟩

/-- Read page `number`'s interior node from the whole page `page`. -/
def read? (page : File.View) (usableSize number : Nat) : Option Node :=
  if usableSize ≤ page.length then do
    let usable := usablePrefix page usableSize
    let header := headerOffset number
    let kind ← kindOfInteriorByte? (← usable.get? header).toNat
    let firstFreeblock ← usable.be? (header + 1) 2
    let count ← usable.be? (header + 3) 2
    let contentStartField ← usable.be? (header + 5) 2
    let fragmented ← usable.be? (header + 7) 1
    let rightChild ← usable.be? (header + 8) 4
    let cells ← (List.range count).mapM fun i => do
      readCell? usable usableSize kind (← usable.be? (header + 12 + 2 * i) 2)
    pure ⟨kind, firstFreeblock, contentStartField, fragmented, rightChild, cells,
      (List.range' usableSize (page.length - usableSize)).filterMap page.get?⟩
  else none

/-! ## Per-page range checks -/

/-- Every cell's payload is on the page: no `spilled` gap. -/
def Node.LocalOnly (node : Node) : Prop := ∀ cell ∈ node.cells, cell.stop?.isSome

instance (node : Node) : Decidable node.LocalOnly := by
  unfold Node.LocalOnly; infer_instance

/-- The per-page range checks of `checkTreePage` (`sqlite3.c` 83631–83905)
that the layout expresses, for a database of `pageCount` pages.

* `pointerArray`: the pointer array ends at or before the content area. This
  is stricter than stock, whose `btreeComputeFreeSpace` (74923) requires only
  `fragmented + contentStart + freeblock sizes ≥ header + 12 + 2·count`; it
  matches `Leaf.Layout.pointers`.
* `contentStart`: the content area starts inside the usable prefix. Stock
  enforces this through `btreeComputeFreeSpace`'s `nFree ≤ usableSize` (74923),
  not in `btreeInitPage`.
* `offsets`: "Offset %u out of range %u..%u" (83751).
* `extents`: "Extends off end of page" (83759), for cells whose extent the
  layout determines; a `spilled` cell's extent is the Overflow gap.
* `headerSize`: "Bad cell header size" (83764): a non-empty local index
  payload's first byte, its record-header size, is at least 2. Stock applies
  this to the local part of spilled payloads too; that belongs to the Overflow
  contract and is not checked here.
* `children`: every child pointer names a page of the database; stock reports
  a page number outside `1..pageCount` through `checkRef` ("invalid page
  number", 83450), and `checkTreePage` silently skips 0.

The upper bounds in `offsets` (`offset + 4 ≤ usableSize`) and `extents` hold
for every node that satisfies `NodeAt`, since all its reads are of the usable
prefix: for such nodes stock's "Extends off end of page" shows up as `read?`
returning `none` (no claim). They are stated for nodes from other sources. -/
structure Node.Bounded (usableSize pageCount number : Nat) (node : Node) : Prop where
  pointerArray : headerOffset number + 12 + 2 * node.cells.length ≤
    contentStartOfField node.contentStartField
  contentStart : contentStartOfField node.contentStartField ≤ usableSize
  offsets : ∀ cell ∈ node.cells,
    contentStartOfField node.contentStartField ≤ cell.offset ∧ cell.offset + 4 ≤ usableSize
  extents : ∀ cell ∈ node.cells, ∀ stop ∈ cell.stop?, stop ≤ usableSize
  headerSize : ∀ cell ∈ node.cells, ∀ payload ∈ cell.key.payload?,
    ∀ first ∈ payload.head?, 2 ≤ first.toNat
  children : ∀ child ∈ node.children, 1 ≤ child ∧ child ≤ pageCount

instance (usableSize pageCount number : Nat) (node : Node) :
    Decidable (node.Bounded usableSize pageCount number) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- The rowid keys of a table interior node, in cell order. -/
def Node.rowids (node : Node) : List Int64 :=
  node.cells.filterMap fun cell => match cell.key with
    | .rowid value => some value
    | _ => none

end Silmaril.Formats.Sqlite.Integrity.Interior
