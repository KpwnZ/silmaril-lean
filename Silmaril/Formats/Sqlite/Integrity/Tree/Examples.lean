module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.Tree.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.Tree.Thms

/-! # A three-level rowid table written by stock SQLite

`data/three-level.db` was written by SQLite 3.54.1, built from the vendored
amalgamation, through ordinary SQL only (generator in `data/README.md`; hash
and native verdicts in the topic `README.md`). It has 512-byte pages, no
reserved bytes, a rollback journal and no auto-vacuum. Table `t` (root page 2)
holds 250 rows: root page 2 has one cell and children 72 and 73, which are
interior pages over 84 leaves.

The expected values below (page order, children, separators, row count) were
read from the file by a separate script, not by `walk?`. These are evaluated
regression checks (`#guard`), not kernel proofs; by `walk?_eq_some_iff`, every
tree `walk?` returns meets `TableTree`. -/
namespace Silmaril.Formats.Sqlite.Integrity.Tree.Files

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree

def threeLevel : Bytes := ⟨include_bytes "data/three-level.db"⟩

/-- The file's header, as the reference decoder reads it (page size 0 if it
could not). -/
def header : Header :=
  (decodeHeader? threeLevel).getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def tree? (root : Nat) : Option BTree := walk? threeLevel header root

/-- Each adjacent row/separator pair with the row equal to the separator. -/
def equalSeparators (entries : List Entry) : Nat :=
  (entries.zip entries.tail).countP fun
    | (.row a, .separator b) => a == b
    | _ => false

def children : BTree → List Nat
  | .node _ interior _ => interior.children
  | .leaf .. => []

/-! ## Header and scope -/

#guard header.pageSize == 512 && header.reserved == 0 && header.pageCount == 88
#guard header.largestRoot == 0 && header.incrementalVacuum == 0
#guard decide (Scope threeLevel header)

/-! ## Table `t`: root page 2, three levels -/

#guard (tree? 2).isSome
-- Every page but page 1 (the schema), in preorder: 2, then 72 and its 37
-- leaves 3–39, then 73 and its 47 leaves 40–71, 74–88.
#guard (tree? 2).map (·.pages) ==
  some ([2, 72] ++ List.range' 3 37 ++ [73] ++ List.range' 40 32 ++ List.range' 74 15)
#guard (tree? 2).map (·.pages.length) == some 87
#guard (tree? 2).map children == some [72, 73]
#guard ((tree? 2).bind fun
    | .node _ interior _ => some (interior.rowids.map Int64.toInt)
    | .leaf .. => none) == some [111]
-- Height 2: three levels, every leaf at depth 2 (`walk?` builds the tree at
-- the height `leftHeight?` finds, so the leaves are at a common depth).
#guard leftHeight? threeLevel header maxLevels 2 == some 2
#guard (tree? 2).any fun tree => tree.nodes.countP (fun entry => entry.2 matches .leaf _) == 84
-- The flattened rows: 250 rowids 1..250 in order, across 84 leaves.
#guard (tree? 2).map (fun tree => (tree.rows.filterMap Cell.rowid).map Int64.toInt) ==
  some ((List.range' 1 250).map Int.ofNat)
-- Both forms of the order check accept it.
#guard (tree? 2).any fun tree => sqliteOrderOk tree && decide tree.Ordered
-- Stock separators are inclusive in practice: every one of the 83 separators
-- (1 at the root, 36 + 46 below) equals the last rowid of its left subtree.
#guard (tree? 2).map (equalSeparators ·.entries) == some 83
#guard (tree? 2).map (fun tree => tree.entries.countP (· matches .separator _)) == some 83

-- A subtree is itself a table tree: page 72 is a two-level tree over 37 leaves.
#guard (tree? 72).map (·.pages.length) == some 38
#guard leftHeight? threeLevel header maxLevels 72 == some 1

/-! ## `sqlite_schema`: page 1 is a single leaf after the 100-byte header -/

#guard (tree? 1).map (·.pages) == some [1]
#guard (tree? 1).map (·.rows.length) == some 1

/-! ## No claim

`walk? = none` says only that no tree in the class exists; these are not
corruption verdicts. -/

-- Page 0 is no page.
#guard (tree? 0).isNone
-- With a smaller page count than the header's, the header contract fails.
#guard (walk? threeLevel { header with pageCount := 87 } 2).isNone
-- With a depth budget of two levels, the three-level tree is out of reach.
#guard leftHeight? threeLevel header 2 2 == none

/-! ## Separator inclusivity, on in-memory entry sequences

`BTree.Ordered` appends the initial bound `LARGEST_INT64` as a separator. A
row may equal the separator after it (`keyCanBeEqual`); a separator must be
below whatever follows it, and rows strictly increase. -/

#guard decide (List.IsChain Entry.Step [.row 5, .separator 5, .row 6, .separator largestInt64])
#guard !decide (List.IsChain Entry.Step [.row 5, .separator 5, .row 5])
#guard !decide (List.IsChain Entry.Step [.row 4, .separator 5, .separator 5])
#guard !decide (List.IsChain Entry.Step [.row 5, .row 5])
-- An interior separator equal to `LARGEST_INT64` before an empty rightmost
-- leaf fails, as in the C check.
#guard !decide (List.IsChain Entry.Step [.separator largestInt64, .separator largestInt64])

end Silmaril.Formats.Sqlite.Integrity.Tree.Files
