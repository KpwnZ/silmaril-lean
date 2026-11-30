module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public import Silmaril.Formats.Sqlite.Record.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public meta import Silmaril.Formats.Sqlite.Record.Defs

/-! # Stock files with spilled payloads

`data/overflow-table.db` and `data/overflow-index.db` were written by the
pinned SQLite 3.54.1 shell through ordinary SQL (generator, hashes and native
verdicts in `data/README.md`). Neither file is edited, and no mutated file is
used anywhere.

For each b-tree cell that carries a payload, an untrusted page walker below
finds where the payload starts (`payloadSite?`), and `classify` judges it. The
checks are:

- every cell is `admitted` (no `invalid`, no `unsupported`);
- the reconstructed records decode to exactly the values the SQL inserted;
- index interior cells spill too;
- the b-tree pages plus the overflow pages the cells consume are exactly
  `1..pageCount`, each once. This is the global rule a later ownership check
  will state, here only evaluated.

These are evaluated regression checks (`#guard`), not kernel proofs. The local
split arithmetic for the fixture's lengths is kernel-checked (`decide`). -/
namespace Silmaril.Formats.Sqlite.Integrity.Overflow.Examples

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity.Overflow

def tableFile : Bytes := ⟨include_bytes "data/overflow-table.db"⟩
def indexFile : Bytes := ⟨include_bytes "data/overflow-index.db"⟩

/-! ## An untrusted page walker (fixtures only) -/

/-- The geometry the database header records. -/
def geometryOf (bytes : Bytes) : Geometry :=
  let view := File.View.ofBytes bytes
  let field := (view.be? 16 2).getD 0
  let pageSize := if field = 1 then 65536 else field
  ⟨pageSize, pageSize - (view.be? 20 1).getD 0, (view.be? 28 4).getD 0⟩

/-- Page-header offset: page 1 starts after the 100-byte database header. -/
def headerAt (number : Nat) : Nat := if number = 1 then 100 else 0

/-- The page's type byte. -/
def pageType (bytes : Bytes) (number : Nat) : Option Nat := do
  let page ← pageView? (File.View.ofBytes bytes) (geometryOf bytes) number
  (page.get? (headerAt number)).map UInt8.toNat

def formOf : Nat → Option CellForm
  | 13 => some .tableLeaf
  | 10 => some .indexLeaf
  | 2 => some .indexInterior
  | _ => none

/-- Every payload-bearing cell: page number, form, and its verdict (`none`
when the walker cannot even find the cell's payload, so no cell is dropped). -/
def sites (bytes : Bytes) : List (Nat × CellForm × Option Verdict) :=
  let g := geometryOf bytes
  let file := File.View.ofBytes bytes
  (List.range' 1 g.pageCount).flatMap fun number =>
    match pageView? file g number, (pageType bytes number).bind formOf with
    | some page, some form =>
      let hdr := headerAt number
      let interior := if form = .indexInterior then 4 else 0
      let count := (page.be? (hdr + 3) 2).getD 0
      let usable := (page.sub? 0 g.usable).getD page
      (List.range count).map fun i => (number, form, do
        let offset ← page.be? (hdr + 8 + interior + 2 * i) 2
        let (length, payloadAt) ← payloadSite? usable form offset
        pure (classify file g page form.kind payloadAt length))
    | _, _ => []

def cells (bytes : Bytes) : List (Nat × CellForm × Verdict) :=
  (sites bytes).filterMap fun (number, form, verdict) => verdict.map ((number, form, ·))

def admitted : Verdict → Option Payload
  | .admitted payload => some payload
  | _ => none

def payloads (bytes : Bytes) : List Payload := (cells bytes).filterMap (admitted ·.2.2)

def records (bytes : Bytes) (form : CellForm) : List (List Value) :=
  ((cells bytes).filter (·.2.1 == form)).filterMap fun (_, _, verdict) => do
    let payload ← admitted verdict
    let values ← Record.decode? .utf8 ⟨⟨payload.bytes.toArray⟩⟩
    pure values.toList

/-- B-tree pages (any b-tree type byte). -/
def treePages (bytes : Bytes) : List Nat :=
  (List.range' 1 (geometryOf bytes).pageCount).filter fun n =>
    (pageType bytes n).any ([2, 5, 10, 13].contains ·)

/-- The pages consumed by overflow chains, all cells together. -/
def consumed (bytes : Bytes) : List Nat := (payloads bytes).flatMap (·.pages)

/-- The text `"1,2,3,…,1500"`, of which the SQL inserted prefixes. -/
def digits : String := ",".intercalate ((List.range 1500).map fun i => toString (i + 1))

def prefixText (n : Nat) : Value := .text (String.ofList (digits.toList.take n))

def twoDigits (i : Nat) : String := if i < 10 then s!"0{i}" else toString i

/-! ## Local split arithmetic for 512-byte pages (usable 512), kernel-checked -/

example : PayloadKind.tableLeaf.maxLocal 512 = 477 ∧ PayloadKind.index.maxLocal 512 = 102 ∧
    minLocal 512 = 39 := by decide
/- Table record payloads are `length(v) + 4` bytes (header 4: size, NULL rowid
alias, two-byte TEXT serial type). -/
example : localSize .tableLeaf 512 477 = 477 := by decide              -- v of 473: fits
example : localSize .tableLeaf 512 478 = 39 := by decide               -- surplus 478 > 477: minLocal
example : localSize .tableLeaf 512 600 = 92 ∧ overflowPages 512 600 92 = 1 := by decide
example : localSize .tableLeaf 512 985 = 477 ∧ overflowPages 512 985 477 = 1 := by decide
example : localSize .tableLeaf 512 986 = 39 ∧ overflowPages 512 986 39 = 2 := by decide
example : localSize .tableLeaf 512 3004 = 464 ∧ overflowPages 512 3004 464 = 5 := by decide

/-! ## `overflow-table.db` -/

#guard geometryOf tableFile == ⟨512, 512, 17⟩
#guard (sites tableFile).all fun (_, _, v) => (v.bind admitted).isSome
-- Page 1 (schema) holds one cell; the table's leaves hold the seven rows.
#guard (cells tableFile).length == 8
-- Rows 2–6 spill (payloads 478, 600, 985, 986 and 3004 bytes); 1 and 7 do not.
#guard ((payloads tableFile).map (·.bytes.length)).filter (· ≥ 400) == [477, 478, 600, 985, 986, 3004]
#guard (((payloads tableFile).map (·.pages.length)).filter (· > 0)).mergeSort == [1, 1, 1, 2, 5]
#guard (records tableFile .tableLeaf).filter (·.length == 2) ==
  [[.null, prefixText 473], [.null, prefixText 474], [.null, prefixText 596],
   [.null, prefixText 981], [.null, prefixText 982], [.null, prefixText 3000],
   [.null, .text "small"]]
#guard (treePages tableFile ++ consumed tableFile).mergeSort == List.range' 1 17

/-! ## `overflow-index.db` -/

#guard geometryOf indexFile == ⟨512, 512, 77⟩
#guard (sites indexFile).all fun (_, _, v) => (v.bind admitted).isSome
-- Two schema rows, 24 table rows, 24 index entries.
#guard (sites indexFile).length == 50
-- One index interior page (type 2), whose cells spill.
#guard ((cells indexFile).filter (·.2.1 == .indexInterior)).length == 2
#guard ((cells indexFile).filter (·.2.1 == .indexInterior)).all fun (_, _, v) =>
  (admitted v).any (·.pages.length > 0)
-- Index entries (leaf and interior together) are exactly `(v_i, i)`, in key order.
#guard ((records indexFile .indexLeaf ++ records indexFile .indexInterior).filter
    (·.length == 2)).length == 24
#guard ((List.range' 1 24).all fun i =>
  let entry : List Value :=
    [.text (twoDigits i ++ ":" ++ String.ofList (digits.toList.take (120 + 40 * i))),
     .integer (Int64.ofNat i)]
  (records indexFile .indexLeaf ++ records indexFile .indexInterior).contains entry)
-- Table rows: `(NULL, v_i)` for i = 1..24.
#guard ((List.range' 1 24).all fun i =>
  (records indexFile .tableLeaf).contains
    [.null, .text (twoDigits i ++ ":" ++ String.ofList (digits.toList.take (120 + 40 * i)))])
#guard (treePages indexFile ++ consumed indexFile).mergeSort == List.range' 1 77

end Silmaril.Formats.Sqlite.Integrity.Overflow.Examples
