module
public import Silmaril.Formats.Sqlite.Integrity.Model.Defs
public import Silmaril.Formats.Sqlite.Varint.Defs

/-! # Spilled payloads: local split and overflow chains, in file bytes

A b-tree cell whose payload is larger than its page's `maxLocal` keeps a
prefix of the payload on the page, followed by a four-byte page number. That
number starts a chain of overflow pages. Each overflow page begins with the
four-byte number of the next page (zero on the last one) and carries the next
`usable - 4` payload bytes. The last page carries the remainder.

This module states that layout byte for byte (`ChainAt`, `PayloadAt`) and
gives an executable reader for it (`readChain?`, `readPayload?`). The layout
is shared by the cells of table leaves (page type 13) and of index leaves
and index interiors (types 10 and 2). Table interior cells (type 5) carry
no payload. `Thms.lean` proves the reader exact for the statement, and
proves that a chain consumes distinct, in-range pages and has exactly
`ceil (remaining / (usable - 4))` of them.

Pinned reference: SQLite 3.54.1, `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`
(SHA-256 `0c657666…ee52`), and the file format, §1.6 "B-tree Pages":
<https://www.sqlite.org/fileformat2.html#b_tree_pages>.

| `sqlite3.c` (3.54.1)                                 | Line          | Here                       |
|-------------------------------------------------------|---------------|----------------------------|
| `maxLocal`, `minLocal`, `maxLeaf`, `minLeaf`          | 76198–76201   | `PayloadKind.maxLocal`, `minLocal` |
| page kind selects `maxLeaf` or `maxLocal`             | 74797–74829   | `PayloadKind`              |
| `btreePayloadToLocal` (and `…AdjustSizeForOverflow`)  | 73967–73980   | `localSize`                |
| overflow page count `nPage`, first pointer at `nSize-4` | 83783–83784 | `overflowPages`, `PayloadAt.spill` |
| `checkList(…, 0, …)`: walk until a zero link, count   | 83496–83560   | `ChainAt`                  |
| `checkRef`: "invalid page number", "2nd reference"    | 83448–83456   | `InRange`; `ChainAt.nodup` (local); the global rule is the caller's |

This is a layout statement, not C semantics. It does not model `accessPayload`,
the pager, page-cache reads, `u16`/`u32` arithmetic or `CORRUPT_DB` paths. The
support gate (`Supported`) excludes the inputs on which those would differ. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Overflow

open Silmaril.Formats.Sqlite

/-! ## Geometry and the local split -/

/-- The database-wide numbers a chain depends on: page size, usable size
(page size minus the reserved tail) and the page count against which page
numbers are checked (`nCkPage` in `checkRef`). -/
structure Geometry where
  pageSize : Nat
  usable : Nat
  pageCount : Nat
  deriving DecidableEq, Repr

namespace Geometry

/-- The geometry a decoded `Integrity.Header` denotes. -/
def ofHeader (header : Header) : Geometry :=
  ⟨header.pageSize, header.usableSize, header.pageCount⟩

/-- Payload bytes carried by one overflow page: all of its usable bytes after
the four-byte link. -/
def content (g : Geometry) : Nat := g.usable - 4

/-- The geometry this layer supports. SQLite refuses to open a database with
fewer than 480 usable bytes per page, and the reserved tail lies inside the
page. -/
structure Supported (g : Geometry) : Prop where
  usable_ge : 480 ≤ g.usable
  usable_le : g.usable ≤ g.pageSize

instance (g : Geometry) : Decidable g.Supported :=
  decidable_of_iff (480 ≤ g.usable ∧ g.usable ≤ g.pageSize)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end Geometry

/-- Which local-payload bounds a cell uses. Table leaves use `maxLeaf`/`minLeaf`;
index leaves and index interiors use `maxLocal`/`minLocal` (`sqlite3.c`
74797–74829). Table interior cells have no payload. -/
inductive PayloadKind where
  /-- Table leaf cells (page type 13). -/
  | tableLeaf
  /-- Index leaf and index interior cells (page types 10 and 2). -/
  | index
  deriving DecidableEq, Repr

namespace PayloadKind

/-- The largest payload a cell keeps wholly on its page: `maxLeaf = U - 35`
for table leaves, `maxLocal = (U-12)*64/255 - 23` for index cells. -/
def maxLocal : PayloadKind → Nat → Nat
  | .tableLeaf, usable => usable - 35
  | .index, usable => (usable - 12) * 64 / 255 - 23

/-- The page kind of an `Integrity` leaf. -/
def ofLeafKind : LeafKind → PayloadKind
  | .table => .tableLeaf
  | .index => .index

end PayloadKind

/-- The least payload prefix a spilled cell keeps on its page. `minLocal` and
`minLeaf` are the same number (`sqlite3.c` 76199, 76201). -/
def minLocal (usable : Nat) : Nat := (usable - 12) * 32 / 255 - 23

/-- How many payload bytes a cell keeps on its page (`btreePayloadToLocal`,
`sqlite3.c` 73967). A payload that fits is kept whole. Otherwise the local
part is `minLocal` plus the remainder of `length - minLocal` modulo
`usable - 4`, so that the last overflow page is full, unless that exceeds
`maxLocal`, in which case it is `minLocal`. -/
def localSize (kind : PayloadKind) (usable length : Nat) : Nat :=
  if length ≤ kind.maxLocal usable then length
  else
    let surplus := minLocal usable + (length - minLocal usable) % (usable - 4)
    if surplus ≤ kind.maxLocal usable then surplus else minLocal usable

/-- The overflow page count `integrity_check` expects:
`(nPayload - nLocal + usableSize - 5) / (usableSize - 4)` (`sqlite3.c`
83783), that is, the spilled byte count divided by `usable - 4`, rounded up. -/
def overflowPages (usable length localLength : Nat) : Nat :=
  (length - localLength + (usable - 4) - 1) / (usable - 4)

/-! ## Reading bytes -/

/-- The `count` bytes of `view` from `offset`, when all are inside it. -/
def slice (view : File.View) (offset count : Nat) : Option (List UInt8) :=
  (List.range count).mapM fun i => view.get? (offset + i)

/-- Page `number` of `file` (1-based), when the whole page is in the file. -/
def pageView? (file : File.View) (g : Geometry) (number : Nat) : Option File.View :=
  file.sub? ((number - 1) * g.pageSize) g.pageSize

/-- A page number `checkRef` accepts: between 1 and the page count. -/
def InRange (g : Geometry) (number : Nat) : Prop := 1 ≤ number ∧ number ≤ g.pageCount

instance (g : Geometry) (number : Nat) : Decidable (InRange g number) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## The byte-level statement -/

/-- `ChainAt file g page remaining pages bytes`: starting at overflow page
`page`, with `remaining` payload bytes still to read, the chain visits
`pages` in order and yields `bytes`.

Each visited page is in range and in the file. Its first four bytes are the
big-endian number of the next page. A page is the last exactly when the
remaining bytes fit in its `usable - 4` content bytes. Its link must then be
zero, and it contributes the first `remaining` content bytes. A page that is
not last has a nonzero link, since the next page is in range, and
contributes all `usable - 4` content bytes. So reads stay inside each page's
usable prefix, and the reserved tail is never read. -/
inductive ChainAt (file : File.View) (g : Geometry) :
    Nat → Nat → List Nat → List UInt8 → Prop where
  | last {page remaining : Nat} {view : File.View} {bytes : List UInt8}
      (range : InRange g page) (inFile : pageView? file g page = some view)
      (positive : 0 < remaining) (fits : remaining ≤ g.content)
      (link : view.be? 0 4 = some 0) (data : slice view 4 remaining = some bytes) :
      ChainAt file g page remaining [page] bytes
  | next {page next remaining : Nat} {view : File.View} {pages : List Nat}
      {head tail : List UInt8}
      (range : InRange g page) (inFile : pageView? file g page = some view)
      (more : g.content < remaining)
      (link : view.be? 0 4 = some next) (data : slice view 4 g.content = some head)
      (rest : ChainAt file g next (remaining - g.content) pages tail) :
      ChainAt file g page remaining (page :: pages) (head ++ tail)

/-- A cell's payload, reconstructed. -/
structure Payload where
  /-- The whole payload: the local part followed by the overflow content. -/
  bytes : List UInt8
  /-- The overflow pages the payload consumes, in chain order (empty when it
  does not spill). A global ownership rule must count each of them once. -/
  pages : List Nat
  /-- The page offset just past the cell's on-page bytes: the end of the
  local payload, plus the four-byte first-page pointer when it spills. The
  cell layer pads this to SQLite's four-byte minimum cell size. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- `PayloadAt file g page kind payloadAt length payload`: a cell of kind
`kind` on `page`, whose payload of `length` bytes starts at page offset
`payloadAt`, denotes `payload`.

A payload of at most `maxLocal` bytes lies wholly on the page. A larger one
keeps `localSize` bytes on the page, followed by the four-byte number of its
first overflow page, inside the usable prefix. The rest is read from the
chain, which must hold exactly the spilled `length - localSize` bytes. -/
inductive PayloadAt (file : File.View) (g : Geometry) (page : File.View) (kind : PayloadKind)
    (payloadAt length : Nat) : Payload → Prop where
  | inline {bytes : List UInt8}
      (small : length ≤ kind.maxLocal g.usable) (fits : payloadAt + length ≤ g.usable)
      (data : slice page payloadAt length = some bytes) :
      PayloadAt file g page kind payloadAt length ⟨bytes, [], payloadAt + length⟩
  | spill {first : Nat} {pages : List Nat} {head tail : List UInt8}
      (spills : kind.maxLocal g.usable < length)
      (fits : payloadAt + localSize kind g.usable length + 4 ≤ g.usable)
      (data : slice page payloadAt (localSize kind g.usable length) = some head)
      (pointer : page.be? (payloadAt + localSize kind g.usable length) 4 = some first)
      (chain : ChainAt file g first (length - localSize kind g.usable length) pages tail) :
      PayloadAt file g page kind payloadAt length
        ⟨head ++ tail, pages, payloadAt + localSize kind g.usable length + 4⟩

/-! ## The executable reader -/

/-- Follow a chain from `page` for `remaining` bytes, visiting at most `fuel`
pages. The fuel is the explicit termination bound. `readPayload?` passes
`overflowPages`, which `readChain?_complete` shows is enough. -/
def readChain? (file : File.View) (g : Geometry) :
    (fuel page remaining : Nat) → Option (List Nat × List UInt8)
  | 0, _, _ => none
  | fuel + 1, page, remaining =>
    if InRange g page ∧ 0 < remaining then
      match pageView? file g page with
      | none => none
      | some view =>
        match view.be? 0 4 with
        | none => none
        | some next =>
          if remaining ≤ g.content then
            if next = 0 then (slice view 4 remaining).map fun bytes => ([page], bytes)
            else none
          else
            match slice view 4 g.content, readChain? file g fuel next (remaining - g.content) with
            | some head, some (pages, tail) => some (page :: pages, head ++ tail)
            | _, _ => none
    else none

/-- Reconstruct a cell's payload from its kind, payload offset and length. -/
def readPayload? (file : File.View) (g : Geometry) (page : File.View) (kind : PayloadKind)
    (payloadAt length : Nat) : Option Payload :=
  if length ≤ kind.maxLocal g.usable then
    if payloadAt + length ≤ g.usable then
      (slice page payloadAt length).map fun bytes => ⟨bytes, [], payloadAt + length⟩
    else none
  else
    let localLength := localSize kind g.usable length
    if payloadAt + localLength + 4 ≤ g.usable then
      match slice page payloadAt localLength, page.be? (payloadAt + localLength) 4 with
      | some head, some first =>
        match readChain? file g (overflowPages g.usable length localLength) first
            (length - localLength) with
        | some (pages, tail) => some ⟨head ++ tail, pages, payloadAt + localLength + 4⟩
        | none => none
      | _, _ => none
    else none

/-! ## Verdicts: admitted, invalid, unsupported -/

/-- Why an input is outside this layer's support. -/
inductive Gap where
  /-- Fewer than 480 usable bytes, or a reserved tail larger than the page. -/
  | geometry
  /-- A payload length of `2^31` or more. SQLite holds payload sizes in `u32`
  and `int` arithmetic, and never writes one above `SQLITE_MAX_LENGTH`
  (at most `2^31 - 1`). Here lengths are unbounded naturals, so the two
  could differ, and such a length is not judged. -/
  | length
  deriving DecidableEq, Repr

/-- The inputs this layer judges. -/
def Supported (g : Geometry) (length : Nat) : Prop := g.Supported ∧ length < 2 ^ 31

instance (g : Geometry) (length : Nat) : Decidable (Supported g length) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The outcome for one cell's payload. -/
inductive Verdict where
  /-- The payload meets `PayloadAt`; here it is. -/
  | admitted (payload : Payload)
  /-- Supported, and no payload meets `PayloadAt`. -/
  | invalid
  /-- Outside support; nothing is claimed. -/
  | unsupported (gap : Gap)
  deriving DecidableEq, Repr

/-- Judge one cell's payload. -/
def classify (file : File.View) (g : Geometry) (page : File.View) (kind : PayloadKind)
    (payloadAt length : Nat) : Verdict :=
  if ¬ g.Supported then .unsupported .geometry
  else if 2 ^ 31 ≤ length then .unsupported .length
  else match readPayload? file g page kind payloadAt length with
    | some payload => .admitted payload
    | none => .invalid

/-! ## Where a payload starts, for each cell form -/

/-- The three cell forms that carry a payload. -/
inductive CellForm where
  /-- Table leaf: payload-length varint, rowid varint, payload. -/
  | tableLeaf
  /-- Index leaf: payload-length varint, payload. -/
  | indexLeaf
  /-- Index interior: four-byte left child, payload-length varint, payload. -/
  | indexInterior
  deriving DecidableEq, Repr

/-- The local-size bounds a cell form uses. -/
def CellForm.kind : CellForm → PayloadKind
  | .tableLeaf => .tableLeaf
  | .indexLeaf | .indexInterior => .index

/-- The payload length and the page offset of the payload, for the cell at
`offset`, read with the shared varint reader (`Varint.readNat?`, part of
the trusted record boundary, as in `Layout`). Callers pass the page's usable
prefix, so the cell header is read from it. -/
def payloadSite? (page : File.View) (form : CellForm) (offset : Nat) : Option (Nat × Nat) :=
  match form with
  | .tableLeaf => do
    let (length, keyAt) ← Varint.readNat? page offset
    let (_, payloadAt) ← Varint.readNat? page keyAt
    pure (length, payloadAt)
  | .indexLeaf => Varint.readNat? page offset
  | .indexInterior => Varint.readNat? page (offset + 4)

/-- Read the payload of the cell at `offset`, ungated. `readCell?_eq_some_iff`
relates it to `PayloadAt` when `0 < usable - 4`. Judging a cell goes through
`classifyCell`, which applies the support gate. -/
def readCell? (file : File.View) (g : Geometry) (page : File.View) (form : CellForm)
    (offset : Nat) : Option Payload := do
  let (length, payloadAt) ← payloadSite? page form offset
  readPayload? file g page form.kind payloadAt length

/-- Judge the cell at `offset`: `none` when its payload site cannot be read
(`payloadSite?`), otherwise `classify` on that site, with the support gate.
Callers pass the page's usable prefix (or the whole page), as for
`payloadSite?`. A shorter view can make a stock-valid cell `invalid`. -/
def classifyCell (file : File.View) (g : Geometry) (page : File.View) (form : CellForm)
    (offset : Nat) : Option Verdict :=
  (payloadSite? page form offset).map fun site =>
    classify file g page form.kind site.2 site.1

end Silmaril.Formats.Sqlite.Integrity.Overflow
