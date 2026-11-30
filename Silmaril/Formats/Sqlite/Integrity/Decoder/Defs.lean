module
public import Silmaril.Formats.Sqlite.Integrity.Layout.Defs

/-! # A reference decoder (untrusted)

`decode?` reads the decoded database a file denotes, for use with
`checkFile`. It is not trusted for soundness: `checkFile` checks its output
against `Realizes`, and `Layout/Thms.lean` shows the realizing database is
unique. `Decoder/Thms.lean` proves it complete: it returns every database a
file realizes whose page count passes `PageCountGuard`, which the mandatory
geometry implies. A file that realizes no database, or only one with a page
count implausibly larger than the file, gives no verdict. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

def decodeHeader? (file : Bytes) : Option Header := do
  let view := fileView file
  pure {
    pageSizeField := ← view.be? 16 2, writeVersion := ← view.be? 18 1,
    readVersion := ← view.be? 19 1, reserved := ← view.be? 20 1,
    changeCounter := ← view.be? 24 4, pageCount := ← view.be? 28 4,
    freelistTrunk := ← view.be? 32 4, freelistCount := ← view.be? 36 4,
    schemaFormat := ← view.be? 44 4, largestRoot := ← view.be? 52 4,
    encoding := ← view.be? 56 4, incrementalVacuum := ← view.be? 64 4,
    versionValidFor := ← view.be? 92 4 }

def decodeLeaf? (page : File.View) (usableSize number : Nat) (kind : LeafKind) : Option Leaf := do
  let at_ := headerOffset number
  let firstFreeblock ← page.be? (at_ + 1) 2
  let count ← page.be? (at_ + 3) 2
  let contentStartField ← page.be? (at_ + 5) 2
  let fragmented ← page.be? (at_ + 7) 1
  let offsets ← (List.range count).mapM fun i => page.be? (at_ + 8 + 2 * i) 2
  let cells := offsets.map (cellAt (usablePrefix page usableSize) kind usableSize)
  pure {
    kind, firstFreeblock, contentStartField, fragmented, cells
    reservedTail := (List.range' usableSize (page.length - usableSize)).filterMap page.get?
    unallocated := (uncovered cells (at_ + 8 + 2 * cells.length) usableSize).filterMap page.get? }

def decodePage? (file : Bytes) (header : Header) (number : Nat) : Option Page :=
  match pageView? file header number with
  | none => some .absent
  | some page =>
    match page.get? (headerOffset number) with
    | none => some .absent
    | some byte =>
      if byte.toNat = 13 then .leaf <$> decodeLeaf? page header.usableSize number .table
      else if byte.toNat = 10 then .leaf <$> decodeLeaf? page header.usableSize number .index
      else if byte.toNat = 5 then some (.interior .table)
      else if byte.toNat = 2 then some (.interior .index)
      else some (.other byte.toNat)

/-- The decoder's allocation guard: it refuses header page counts
implausibly larger than the file. `GeometryValid` implies it. -/
abbrev PageCountGuard (file : Bytes) (header : Header) : Prop :=
  header.pageCount ≤ file.length / 512 + 1

def decode? (file : Bytes) : Option Database := do
  let header ← decodeHeader? file
  guard (PageCountGuard file header)
  let pages ← (List.range header.pageCount).mapM fun i => decodePage? file header (i + 1)
  pure ⟨header, file.length, pages⟩

end Silmaril.Formats.Sqlite.Integrity
