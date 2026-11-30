module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.Interior.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Interior.Thms

/-! # Interior pages of stock SQLite files

`data/table-index.db`, `data/schema-interior.db` and `data/spilled-index.db`
were written by SQLite 3.54.1, built from the vendored amalgamation, through
ordinary SQL only (generator in `data/README.md`; hashes and native verdicts
in the topic `README.md`). They use 512-byte pages and no reserved bytes.

The expected values below (child pointers, rowid separators, payload lengths)
were read from the files by a separate script, not by `read?`. These are
evaluated regression checks (`#guard`), not kernel proofs; by
`read?_eq_some_iff`, each node `read?` returns meets the contract `NodeAt`. -/
namespace Silmaril.Formats.Sqlite.Integrity.Interior.Files

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Interior

def tableIndex : Bytes := ⟨include_bytes "data/table-index.db"⟩
def schemaInterior : Bytes := ⟨include_bytes "data/schema-interior.db"⟩
def spilledIndex : Bytes := ⟨include_bytes "data/spilled-index.db"⟩

/-- Page `number` of a 512-byte-page file. -/
def page? (file : Bytes) (number : Nat) : Option File.View :=
  (File.View.ofBytes file).sub? ((number - 1) * 512) 512

/-- Page `number`'s interior node, read as page `number` with all 512 bytes
usable. -/
def node? (file : Bytes) (number : Nat) : Option Node :=
  (page? file number).bind (read? · 512 number)

/-- The page-type byte of page `number`. -/
def typeByte? (file : Bytes) (number : Nat) : Option Nat :=
  (page? file number).bind fun page => (page.get? (headerOffset number)).map UInt8.toNat

/-- The decoded record of a local index payload. -/
def record? (payload : List UInt8) : Option (List (Option Value)) :=
  (Record.parse? (File.View.ofBytes ⟨⟨payload.toArray⟩⟩)).map fun parsed =>
    parsed.columns.toList.map (Record.Column.value? .utf8)

def payloadLengths (node : Node) : List (Option Nat) :=
  node.cells.map fun cell => match cell.key with
    | .onPage payload => some payload.length
    | .spilled length => some length
    | .rowid _ => none

/-! ## The files' geometry: 512-byte pages, no reserved bytes -/

#guard [tableIndex, schemaInterior, spilledIndex].all fun file =>
  (File.View.ofBytes file).be? 16 2 == some 512 && (File.View.ofBytes file).be? 20 1 == some 0
#guard (File.View.ofBytes tableIndex).be? 28 4 == some 19
#guard (File.View.ofBytes schemaInterior).be? 28 4 == some 55
#guard (File.View.ofBytes spilledIndex).be? 28 4 == some 89

/-! ## `table-index.db`: a type 5 root (table `t`) and a type 2 root (index `tv`) -/

#guard (node? tableIndex 2).map (·.kind) == some .table
#guard (node? tableIndex 2).map (·.children) == some [6, 7, 8, 10, 13, 15, 17, 19]
#guard (node? tableIndex 2).map (·.rowids) == some [56, 112, 164, 215, 266, 317, 368]
#guard (node? tableIndex 2).map (·.contentStartField) == some 472
#guard (node? tableIndex 2).any fun node => decide (node.Bounded 512 19 2 ∧ node.LocalOnly)

#guard (node? tableIndex 3).map (·.kind) == some .index
#guard (node? tableIndex 3).map (·.children) == some [4, 5, 9, 11, 12, 14, 16, 18]
#guard (node? tableIndex 3).map payloadLengths == some ([7, 7, 6, 7, 7, 7, 7].map some)
-- Stock SQLite left a freeblock and two fragmented bytes on this page: they are
-- recorded, not followed.
#guard (node? tableIndex 3).map (fun node => (node.firstFreeblock, node.fragmented)) ==
  some (455, 2)
#guard (node? tableIndex 3).any fun node => decide (node.Bounded 512 19 3 ∧ node.LocalOnly)
-- Index interior cells hold whole index entries: (v, rowid) = (146, 309), and
-- 309 * 7919 % 1009 = 146.
#guard ((node? tableIndex 3).bind fun node => node.cells.head?.bind (·.key.payload?.bind record?))
  == some [some (.integer 146), some (.integer 309)]
#guard (node? tableIndex 3).any fun node => node.cells.all fun cell =>
  (cell.key.payload?.bind record?).any fun values => values.length == 2 && values.all (·.isSome)

-- The children of both roots are leaves of the root's kind.
#guard [6, 7, 8, 10, 13, 15, 17, 19].all (typeByte? tableIndex · == some 13)
#guard [4, 5, 9, 11, 12, 14, 16, 18].all (typeByte? tableIndex · == some 10)
-- A leaf page has no interior node.
#guard node? tableIndex 6 == none && node? tableIndex 4 == none

-- The usable prefix bounds every read: with 400 usable bytes the cells of page 2
-- (content from 472) are unreadable, so there is no node, rather than a read of
-- the reserved tail.
#guard (page? tableIndex 2).bind (read? · 400 2) == none
-- Its cells fill bytes 472–511, so with 4 bytes reserved the last cell would
-- run into the reserved tail: again no node.
#guard (page? tableIndex 2).bind (read? · 508 2) == none
#guard (node? tableIndex 2).map (·.reservedTail) == some []
-- Child pointers are bounded by the page count.
#guard (node? tableIndex 2).any fun node => !decide (node.Bounded 512 18 2)

/-! ## `schema-interior.db`: page 1 is a type 5 interior page after the 100-byte header -/

#guard (node? schemaInterior 1).map (·.kind) == some .table
#guard (node? schemaInterior 1).map (·.rightChild) == some 55
#guard (node? schemaInterior 1).map (·.rowids) ==
  some [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 38]
#guard (node? schemaInterior 1).map (·.children) ==
  some [5, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55]
#guard (node? schemaInterior 1).any fun node => decide (node.Bounded 512 55 1 ∧ node.LocalOnly)
-- Read at offset 0 (as if it were not page 1), page 1 starts with the magic
-- string, which is no page type.
#guard (page? schemaInterior 1).bind (read? · 512 2) == none

/-! ## `spilled-index.db`: index interior cells whose payload spills -/

#guard (node? spilledIndex 2).map (·.kind) == some .table
#guard (node? spilledIndex 2).any fun node => decide (node.Bounded 512 89 2 ∧ node.LocalOnly)
#guard (node? spilledIndex 3).map (·.kind) == some .index
#guard (node? spilledIndex 3).map (·.children) == some [19, 20, 35, 51, 65, 80]
-- Every payload (155 bytes) exceeds maxLocal (102 for 512 usable bytes): a typed
-- gap, not a reading of the overflow chain.
#guard LeafKind.index.maxLocal 512 == 102
#guard (node? spilledIndex 3).map (·.cells.map (·.key)) == some (List.replicate 5 (.spilled 155))
#guard (node? spilledIndex 3).any fun node => !decide node.LocalOnly
-- Bounded holds; it says nothing about the spilled cells' extents.
#guard (node? spilledIndex 3).any fun node => decide (node.Bounded 512 89 3)

/-! ## Index length varints outside the agreed encodings are unreadable

SQLite reads an index payload length as a `u32`, seven bits from each of up to
nine bytes; `Varint.readNat?` uses all eight bits of a ninth byte. The
contract therefore admits only encodings of at most eight bytes with a value
below `2^32`. These in-memory keys (never given to SQLite) fall outside it. -/

/-- A four-byte left child followed by `key`, as a view. -/
def keyView (key : List UInt8) : File.View := File.View.ofBytes ⟨⟨([0, 0, 0, 1] ++ key).toArray⟩⟩

-- A nine-byte varint: SQLite reads 5, `Varint.readNat?` reads 133 (≤ maxLocal 224
-- for 1000 usable bytes).
#guard LeafKind.index.maxLocal 1000 == 224
#guard (Varint.readNat? (keyView (List.replicate 8 0x80 ++ [0x85])) 4).map (·.1) == some 133
#guard readKey? (keyView (List.replicate 8 0x80 ++ [0x85] ++ List.replicate 133 0)) 1000 .index 4
  == none
-- An eight-byte varint of 2^32 + 5: SQLite's `u32` keeps 5.
#guard (Varint.readNat? (keyView [0x80, 0x80, 0x80, 0x90, 0x80, 0x80, 0x80, 0x05]) 4).map (·.1)
  == some (2 ^ 32 + 5)
#guard readKey? (keyView [0x80, 0x80, 0x80, 0x90, 0x80, 0x80, 0x80, 0x05]) 1000 .index 4 == none
-- A two-byte length of 130 (an ordinary encoding) is read as on-page.
#guard (readKey? (keyView ([0x81, 0x02] ++ List.replicate 130 2)) 1000 .index 4).map
  (fun (_, key) => key.payload?.map List.length) == some (some 130)

end Silmaril.Formats.Sqlite.Integrity.Interior.Files
