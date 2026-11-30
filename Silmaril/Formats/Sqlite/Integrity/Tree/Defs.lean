module
public import Silmaril.Formats.Sqlite.Integrity.Interior.Defs
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
public import Silmaril.Formats.Sqlite.Integrity.Physical.Thms

/-! # Rowid table b-trees: structure, depth, page range and key order

This module states when the pages reachable from a root page form a
well-shaped rowid table b-tree, for a restricted class of databases, and gives
an executable walker. `Tree/Thms.lean` proves the walker exact for the
statement (`walk?_eq_some_iff`): it returns a tree exactly when the tree meets
`TableTree`, so there is at most one such tree per root.

**Pages.** A page is read through the existing contracts only: a table leaf
(type 13) is the `Leaf` that `LeafAt` (the landed leaf contract of
`Integrity.Layout`) describes, and a table interior page (type 5) is the
`Interior.Node` that `Interior.NodeAt` describes. Nothing new is read from the
bytes here.

**The statement** (`TableTree`) is a conjunction of independent predicates on a
`BTree` of decoded pages:

* `scope`: the header gates of the restricted class (`Scope`): a rollback
  journal, an authoritative page count, no auto-vacuum, and pages before the
  lock-byte page.
* `realized`: each tree node is the decoded page at its number, and an
  interior node's subtrees are rooted at its children, in order (`BTree.At`).
* `uniform`: every leaf is at the same depth `h` (`BTree.Uniform`), with
  `h + 1 ≤ 20` levels (`BTCURSOR_MAX_DEPTH`).
* `nodup`, `range`: no page occurs twice (so the reachable pages form a tree:
  no cycle, no shared subtree, no repeated child edge) and every page lies in
  `1..pageCount`.
* `pages`: each page passes its per-page checks (`TablePage.Valid`): the leaf
  layout `Leaf.Layout` with no freeblock and every payload local (no
  overflow), and `Interior.Node.Bounded` for interior pages.
* `ordered`: the rowid order of `checkTreePage` (`BTree.Ordered`), over the
  in-order sequence of leaf rowids and separators.

`walk? = none` is **no claim**: it is not a corruption verdict. It conflates
files outside the class (overflow, freeblocks on leaves, auto-vacuum, index
pages, …) with files whose tree breaks a rule here. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Tree

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

/-! ## Scope -/

/-- `BTCURSOR_MAX_DEPTH` (`sqlite3.c` 72180): `checkTreePage` reports "btree
depth exceeds 20" (83680) for a page with more than 20 pages on its path from
the root, the root included. -/
def maxLevels : Nat := 20

/-- The header gates of the restricted class, for `header` read from `file`. -/
structure Scope (file : Bytes) (header : Header) : Prop where
  headerAt : HeaderAt file header
  geometry : header.GeometryValid file.length
  /-- The in-header page count is authoritative. -/
  pageCount : header.changeCounter = header.versionValidFor
  /-- The lock-byte page (at byte 2^30) is not among the pages. -/
  lockByte : header.logicalLength ≤ 1073741824
  /-- A rollback journal: no page lives in a WAL file. -/
  journal : header.readVersion = 1 ∧ header.writeVersion = 1
  /-- No auto-vacuum: no pointer-map pages and no `checkPtrmap` checks. -/
  autoVacuum : header.largestRoot = 0 ∧ header.incrementalVacuum = 0

instance (file : Bytes) (header : Header) : Decidable (Scope file header) :=
  decidable_of_iff
    (HeaderAt file header ∧ header.geometryOk file.length = true ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, (Header.geometryOk_iff ..).mp b, c, d, e, f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨a, (Header.geometryOk_iff ..).mpr b, c, d, e, f⟩⟩

/-! ## Pages -/

/-- A table b-tree page. -/
inductive TablePage where
  | leaf (leaf : Leaf)
  | interior (node : Interior.Node)
  deriving DecidableEq

/-- Page `number`'s meaning as a table b-tree page, through the landed leaf
contract `LeafAt` and the interior contract `Interior.NodeAt`. -/
def PageAt (file : Bytes) (header : Header) (number : Nat) : TablePage → Prop
  | .leaf contents => contents.kind = .table ∧
      ∃ page ∈ pageView? file header number, LeafAt page header.usableSize number contents
  | .interior node => node.kind = .table ∧
      ∃ page ∈ pageView? file header number, Interior.NodeAt page header.usableSize number node

/-- Read page `number` as a table b-tree page. The leaf case runs the
reference decoder and checks its output against `LeafAt`. -/
def readPage? (file : Bytes) (header : Header) (number : Nat) : Option TablePage := do
  let page ← pageView? file header number
  let byte ← page.get? (headerOffset number)
  if byte.toNat = 13 then
    let contents ← decodeLeaf? page header.usableSize number .table
    if decide (contents.kind = .table ∧ LeafAt page header.usableSize number contents) then
      some (.leaf contents)
    else none
  else
    let node ← Interior.read? page header.usableSize number
    if node.kind = .table then some (.interior node) else none

local instance (usable number : Nat) (leaf : Leaf) : Decidable (Leaf.Layout usable number leaf) :=
  decidable_of_iff _ (Leaf.layoutOk_iff usable number leaf)

/-- The per-page checks of the class. A leaf satisfies `Leaf.Layout` (the
leaf rules of `checkTreePage` that `Integrity.Physical` states), has no
freeblock, and keeps every payload on the page (no overflow). An interior
page satisfies `Interior.Node.Bounded`. -/
def TablePage.Valid (header : Header) (number : Nat) : TablePage → Prop
  | .leaf contents => contents.Layout header.usableSize number ∧ contents.firstFreeblock = 0 ∧
      ∀ cell ∈ contents.cells, cell.payloadLength ≤ LeafKind.table.maxLocal header.usableSize
  | .interior node => node.Bounded header.usableSize header.pageCount number

instance (header : Header) (number : Nat) (page : TablePage) :
    Decidable (page.Valid header number) := by
  cases page <;> unfold TablePage.Valid <;> infer_instance

/-! ## Trees -/

/-- A table b-tree of decoded pages: a leaf, or an interior page with its
subtrees in child order (the left children of its cells, then the rightmost
child). -/
inductive BTree where
  | leaf (number : Nat) (leaf : Leaf)
  | node (number : Nat) (node : Interior.Node) (children : List BTree)

namespace BTree

def number : BTree → Nat
  | .leaf number _ => number
  | .node number _ _ => number

/-- The pages of the tree with their numbers, in preorder. -/
def nodes : BTree → List (Nat × TablePage)
  | .leaf number contents => [(number, .leaf contents)]
  | .node number interior children => (number, .interior interior) :: (children.map nodes).flatten

/-- The page numbers of the tree, in preorder. -/
def pages (tree : BTree) : List Nat := tree.nodes.map (·.1)

/-- The leaf cells of the tree in key order: the flattened table rows, for
logical checks. -/
def rows : BTree → List Cell
  | .leaf _ contents => contents.cells
  | .node _ _ children => (children.map rows).flatten

/-- Each node is the decoded page at its number, and an interior node's
subtrees are rooted at its children, in order. -/
inductive At (file : Bytes) (header : Header) : BTree → Prop
  | leaf {number : Nat} {contents : Leaf} :
      PageAt file header number (.leaf contents) → At file header (.leaf number contents)
  | node {number : Nat} {interior : Interior.Node} {children : List BTree} :
      PageAt file header number (.interior interior) →
      children.map BTree.number = interior.children →
      (∀ child ∈ children, At file header child) →
      At file header (.node number interior children)

/-- Every leaf is at depth `height` below the root. `Uniform` alone accepts a
node without children; together with `BTree.At` (children are the page's
children, which include the rightmost one) no subtree is vacuously uniform. -/
inductive Uniform : Nat → BTree → Prop
  | leaf {number : Nat} {contents : Leaf} : Uniform 0 (.leaf number contents)
  | node {height number : Nat} {interior : Interior.Node} {children : List BTree} :
      (∀ child ∈ children, Uniform height child) →
      Uniform (height + 1) (.node number interior children)

end BTree

/-! ## Rowid order -/

/-- An entry of the in-order key sequence: a leaf row's rowid, or an interior
cell's separator rowid. -/
inductive Entry where
  | row (rowid : Int)
  | separator (rowid : Int)
  deriving DecidableEq, Repr

def Entry.key : Entry → Int
  | .row key => key
  | .separator key => key

/-- Two neighbouring entries are in order: strictly increasing, except that a
row may equal the separator that follows it. -/
def Entry.Step : Entry → Entry → Prop
  | .row a, .separator b => a ≤ b
  | a, b => a.key < b.key

instance : DecidableRel Entry.Step := fun a b => by
  cases a <;> cases b <;> unfold Entry.Step <;> infer_instance

/-- Children's entries interleaved with the separators: `p₀ s₀ p₁ s₁ … pₙ`. -/
def interleave : List Int → List (List Entry) → List Entry
  | separator :: separators, part :: parts =>
    part ++ .separator separator :: interleave separators parts
  | _, parts => parts.flatten

/-- The in-order key sequence: leaf rowids and separators, left to right. -/
def BTree.entries : BTree → List Entry
  | .leaf _ contents => contents.rowids.map .row
  | .node _ interior children =>
    interleave (interior.rowids.map Int64.toInt) (children.map BTree.entries)

/-- `LARGEST_INT64`, the `maxKey` with which `sqlite3BtreeIntegrityCheck`
starts each tree (`sqlite3.c` 84037). -/
def largestInt64 : Int := 2 ^ 63 - 1

/-- The rowid order of `checkTreePage` (`sqlite3.c` 83722–83813), stated over
the in-order sequence followed by the initial bound, which acts as a
separator:

* rows in a leaf strictly increase;
* every row of a cell's left subtree is at most the cell's rowid (equality is
  allowed: `keyCanBeEqual` holds for the first key checked below a separator);
* the cell's rowid is below every key to its right, and separators are below
  the separator or bound that follows them (strict: `keyCanBeEqual` is 0 for
  interior cells);
* the rightmost child inherits its parent's bound.

`Tree/Thms.lean` proves `sqliteOrderOk`, a transcription of the C bookkeeping
(`maxKey`, `keyCanBeEqual`, `*piMinKey`), equivalent to this statement. -/
def BTree.Ordered (tree : BTree) : Prop :=
  (tree.entries ++ [Entry.separator largestInt64]).IsChain Entry.Step

instance (tree : BTree) : Decidable tree.Ordered :=
  decidable_of_iff (adjacentOk (fun a b => decide (Entry.Step a b))
      (tree.entries ++ [Entry.separator largestInt64]) = true)
    ((adjacentOk_iff _ _).trans (by simp [BTree.Ordered]))

/-! ## The statement -/

/-- The pages reachable from `root` form the rowid table b-tree `tree`, in the
restricted class. -/
structure TableTree (file : Bytes) (header : Header) (root : Nat) (tree : BTree) : Prop where
  scope : Scope file header
  root : tree.number = root
  realized : tree.At file header
  /-- Every leaf is at the same depth, within `maxLevels` levels. -/
  uniform : ∃ height, tree.Uniform height ∧ height + 1 ≤ maxLevels
  nodup : tree.pages.Nodup
  range : ∀ number ∈ tree.pages, 1 ≤ number ∧ number ≤ header.pageCount
  pages : ∀ entry ∈ tree.nodes, entry.2.Valid header entry.1
  ordered : tree.Ordered

/-! ## SQLite's rowid bookkeeping, transcribed -/

/-- `checkTreePage`'s rowid checks on one page's keys, in the C order (last
cell first): each key is compared with `maxKey`, allowing equality while
`keyCanBeEqual` holds, then becomes `maxKey`. Returns whether every check
passed and the final `maxKey`. -/
def checkKeys (canEqual : Bool) (maxKey : Int) : List Int → Bool × Int
  | [] => (true, maxKey)
  | key :: keys =>
    let (ok, minKey) := checkKeys false key keys
    (decide (if canEqual then key ≤ maxKey else key < maxKey) && ok, minKey)

mutual
/-- `checkTreePage(iPage, &minKey, maxKey)`'s rowid checks: whether they pass
and the `*piMinKey` it reports. A leaf checks its rowids from the last, the
first with `keyCanBeEqual`. An interior page checks its children and cells
from the right (`sqliteChildren`). -/
def sqliteOrder (maxKey : Int) : BTree → Bool × Int
  | .leaf _ contents => checkKeys true maxKey contents.rowids.reverse
  | .node _ node children => sqliteChildren maxKey (node.rowids.map Int64.toInt) children
/-- An interior page's children and separator rowids, checked from the right
as `checkTreePage` does: first the rightmost child against `maxKey`; then,
for each cell from the last, its rowid strictly below the current `maxKey`
(`keyCanBeEqual` is 0 for interior cells), and its left child against that
rowid. The recursion runs over the lists left to right, but each cell's checks
use the `maxKey` reported by everything to its right, as in the C loop.
Mismatched lengths, which `BTree.At` rules out, fail. -/
def sqliteChildren (maxKey : Int) : List Int → List BTree → Bool × Int
  | [], [right] => sqliteOrder maxKey right
  | key :: keys, left :: rest =>
    let (okRight, rightMin) := sqliteChildren maxKey keys rest
    let (okLeft, leftMin) := sqliteOrder key left
    (okRight && decide (key < rightMin) && okLeft, leftMin)
  | _, _ => (false, maxKey)
end

/-- The rowid checks of `sqlite3BtreeIntegrityCheck` on a whole tree. -/
def sqliteOrderOk (tree : BTree) : Bool := (sqliteOrder largestInt64 tree).1

/-! ## The walker -/

/-- The height of the tree below `number`, along leftmost children, within
`fuel` levels. -/
def leftHeight? (file : Bytes) (header : Header) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, number =>
    match readPage? file header number with
    | some (.leaf _) => some 0
    | some (.interior node) =>
      match node.children.head? with
      | some child => (leftHeight? file header fuel child).map (· + 1)
      | none => none
    | none => none

/-- Build the subtrees at `numbers` in order with `build`, threading the page
budget. -/
def buildAll (build : Nat → Nat → Option (BTree × Nat)) :
    Nat → List Nat → Option (List BTree × Nat)
  | budget, [] => some ([], budget)
  | budget, number :: numbers =>
    match build budget number with
    | none => none
    | some (tree, budget) =>
      match buildAll build budget numbers with
      | none => none
      | some (trees, budget) => some (tree :: trees, budget)

/-- Build the tree of height `height` at `number`, reading at most `budget`
pages, and return the unused budget. A leaf is accepted only at height 0 and
an interior page only above it, so every leaf ends at the same depth. The
budget bounds the pages read on any file, cyclic ones included. -/
def build (file : Bytes) (header : Header) : Nat → Nat → Nat → Option (BTree × Nat)
  | _, 0, _ => none
  | height, budget + 1, number =>
    match height, readPage? file header number with
    | 0, some (.leaf contents) => some (.leaf number contents, budget)
    | height + 1, some (.interior node) =>
      match buildAll (build file header height) budget node.children with
      | some (children, budget) => some (.node number node children, budget)
      | none => none
    | _, _ => none

/-- The walker: check the scope, find the height along the leftmost path,
build the tree of that height reading at most `pageCount` pages, then check
the page-set, per-page and order conditions. -/
def walk? (file : Bytes) (header : Header) (root : Nat) : Option BTree :=
  if decide (Scope file header) then
    match leftHeight? file header maxLevels root with
    | none => none
    | some height =>
      match build file header height header.pageCount root with
      | none => none
      | some (tree, _) =>
        if decide (tree.pages.Nodup ∧
            (∀ number ∈ tree.pages, 1 ≤ number ∧ number ≤ header.pageCount) ∧
            (∀ entry ∈ tree.nodes, entry.2.Valid header entry.1)) && sqliteOrderOk tree then
          some tree
        else none
  else none

end Silmaril.Formats.Sqlite.Integrity.Tree
