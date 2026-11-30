module
public import Silmaril.Formats.Sqlite.File.Defs

/-! # Global page ownership

Every page in `1..pageCount` of a SQLite database has exactly one owner — a
b-tree, an overflow chain or the freelist — unless the format reserves it
(the lock-byte page, and the pointer-map pages of an auto-vacuum database),
and then it has none. This module states that rule declaratively (`Exact`),
gives an executable scan in the shape of SQLite 3.54.1's reference bitmap
(`scan`), and an admission classifier (`classify`).

The rule consumes explicit, typed claims (`Claims`): the pages of each tree,
of each overflow chain and of the freelist, as a traversal of the file would
produce them. Producing them (full root traversal and role extraction) is a
premise of the later integration, not part of this module; see the topic
`README.md`, "Composition contract".

Pinned reference: `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`
(SHA-256 `0c657666…ee52`), `sqlite3BtreeIntegrityCheck` (83931–84084),
`checkRef` (83448–83459), `checkList` (83496–83560) and `ptrmapPageno`
(73790–73802). -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Ownership

open Silmaril.Formats.Sqlite

/-! ## Frame and reserved pages -/

/-- The pages being owned: the landed file header and the authoritative page
count, as `File.Image` records them (SQLite's `nCkPage = btreePagecount`). -/
structure Frame where
  header : File.Header
  pageCount : Nat
  deriving DecidableEq, Repr

def Frame.ofImage (image : File.Image) : Frame := ⟨image.header, image.pageCount⟩

/-- The page containing `PENDING_BYTE` (line 72295), with the build default
`PENDING_BYTE = 0x40000000` (line 24484) that `File.Header.lockPage` fixes. -/
abbrev Frame.lockPage (frame : Frame) : Nat := frame.header.lockPage

/-- A pointer-map page (`PTRMAP_ISPAGE`, line 72314) of an auto-vacuum file. -/
abbrev Frame.pointerMap (frame : Frame) (page : Nat) : Bool := frame.header.isPointerMapPage page

/-- A page the format reserves, so that no tree, chain or freelist may own
it: the lock-byte page (marked referenced before any traversal, 83990–83991)
or a pointer-map page ("pointer map referenced", 84060–84063). -/
def Frame.Reserved (frame : Frame) (page : Nat) : Prop :=
  page = frame.lockPage ∨ frame.pointerMap page = true

instance (frame : Frame) (page : Nat) : Decidable (frame.Reserved page) := by
  unfold Frame.Reserved; infer_instance

/-- A page in `1..pageCount` (the bounds of `checkRef`, line 83449). -/
def Frame.InBounds (frame : Frame) (page : Nat) : Prop := 1 ≤ page ∧ page ≤ frame.pageCount

instance (frame : Frame) (page : Nat) : Decidable (frame.InBounds page) := by
  unfold Frame.InBounds; infer_instance

/-- The pages some claim must own: the unreserved pages of `1..pageCount`. -/
def Frame.unreserved (frame : Frame) : List Nat :=
  (List.range' 1 frame.pageCount).filter fun page => !decide (frame.Reserved page)

/-! ## Typed claims -/

/-- The pages of one b-tree: its root and every other page reached from it. -/
structure TreeClaim where
  root : Nat
  pages : List Nat
  deriving DecidableEq, Repr

/-- The pages of one overflow chain, in link order, with the page holding the
cell whose payload spills. -/
structure ChainClaim where
  cell : Nat
  pages : List Nat
  deriving DecidableEq, Repr

/-- The freelist: its trunk pages and the leaf pages they list. -/
structure FreelistClaim where
  trunks : List Nat
  leaves : List Nat
  deriving DecidableEq, Repr

/-- The freelist claim the landed parser `File.freelist?` returns. -/
def FreelistClaim.ofFile (freelist : File.Freelist) : FreelistClaim :=
  ⟨freelist.trunks, freelist.leaves⟩

/-- Everything claimed, by owner. -/
structure Claims where
  trees : List TreeClaim
  chains : List ChainClaim
  freelist : FreelistClaim
  deriving DecidableEq, Repr

/-- Who claims a page. Two trees with the same root, or two chains from the
same cell, are distinct claims all the same: a page is owned once. -/
inductive Role where
  | tree (root : Nat)
  | overflow (cell : Nat)
  | freelistTrunk
  | freelistLeaf
  deriving DecidableEq, Repr

/-- The landed page-role classification of a claim's role. -/
def Role.kind : Role → File.PageRole
  | .tree _ => .btree
  | .overflow _ => .overflow
  | .freelistTrunk => .freelistTrunk
  | .freelistLeaf => .freelistLeaf

structure Claim where
  page : Nat
  role : Role
  deriving DecidableEq, Repr

/-- Every claim, freelist first, then trees, then chains: the order of
SQLite's scan up to the interleaving of chains with their trees. -/
def Claims.entries (claims : Claims) : List Claim :=
  claims.freelist.trunks.map (⟨·, .freelistTrunk⟩) ++
  claims.freelist.leaves.map (⟨·, .freelistLeaf⟩) ++
  claims.trees.flatMap (fun tree => (tree.root :: tree.pages).map (⟨·, .tree tree.root⟩)) ++
  claims.chains.flatMap (fun chain => chain.pages.map (⟨·, .overflow chain.cell⟩))

/-- The claimed pages, with repeats. -/
def Claims.pages (claims : Claims) : List Nat := claims.entries.map (·.page)

/-! ## The declarative rule -/

/-- Complete, exclusive ownership of `1..pageCount`: every claimed page is in
bounds, no page is claimed twice (whatever the roles, and including a repeat
within one role across trees or chains), no reserved page is claimed, and
every unreserved page in bounds is claimed. -/
structure Exact (frame : Frame) (claims : Claims) : Prop where
  inBounds : ∀ page ∈ claims.pages, frame.InBounds page
  exclusive : claims.pages.Nodup
  unreserved : ∀ page ∈ claims.pages, ¬ frame.Reserved page
  complete : ∀ page, frame.InBounds page → ¬ frame.Reserved page → page ∈ claims.pages

/-! ## The executable scan -/

/-- SQLite's ownership messages, at the level of their class and page. -/
inductive Diagnostic where
  /-- "invalid page number %u" (`checkRef`, line 83450). -/
  | invalidPage (page : Nat)
  /-- "2nd reference to page %u" (`checkRef`, line 83454). -/
  | secondReference (page : Nat)
  /-- "Page %u: never used" (line 84058). -/
  | neverUsed (page : Nat)
  /-- "Page %u: pointer map referenced" (line 84062). -/
  | pointerMapReferenced (page : Nat)
  deriving DecidableEq, Repr

/-- The reference bitmap (`aPgRef`), indexed `0..pageCount`. -/
abbrev Marks := Array Bool

def Marks.has (marks : Marks) (page : Nat) : Bool := marks[page]?.getD false

/-- The bitmap with the lock-byte page marked if it is in range (83990–83991). -/
def initialMarks (frame : Frame) : Marks :=
  (Array.replicate (frame.pageCount + 1) false).setIfInBounds frame.lockPage true

/-- `checkRef` on one claimed page: report it out of bounds or already
referenced, or mark it. Diagnostics accumulate in reverse. -/
def visit (frame : Frame) (state : Marks × List Diagnostic) (page : Nat) :
    Marks × List Diagnostic :=
  if page = 0 ∨ frame.pageCount < page then (state.1, .invalidPage page :: state.2)
  else if state.1.has page then (state.1, .secondReference page :: state.2)
  else (state.1.setIfInBounds page true, state.2)

/-- The final sweep over `1..pageCount` (84044–84066). -/
def sweep (frame : Frame) (marks : Marks) : List Diagnostic :=
  (List.range' 1 frame.pageCount).flatMap fun page =>
    (if !marks.has page && !frame.pointerMap page then [.neverUsed page] else []) ++
    (if marks.has page && frame.pointerMap page then [.pointerMapReferenced page] else [])

/-- One pass over the claims with a bitmap, then the sweep. Linear in the
claims and the page count when the bitmap is updated in place. -/
def scan (frame : Frame) (claims : Claims) : List Diagnostic :=
  let state := claims.pages.foldl (visit frame) (initialMarks frame, [])
  state.2.reverse ++ sweep frame state.1

/-! ## Admission -/

/-- The frames this module admits: the header geometry `File.parse?`
guarantees (a legal page size and at least 480 usable bytes, so the lock page
and the pointer-map stride are SQLite's), and a page count SQLite can
address. -/
structure Frame.Admitted (frame : Frame) : Prop where
  pageSize : File.validPageSize frame.header.pageSize = true
  reserved : frame.header.reserved ≤ frame.header.pageSize
  usable : 480 ≤ frame.header.usableSize
  limit : frame.pageCount ≤ 4294967294

instance (frame : Frame) : Decidable frame.Admitted :=
  decidable_of_iff (File.validPageSize frame.header.pageSize = true ∧
      frame.header.reserved ≤ frame.header.pageSize ∧ 480 ≤ frame.header.usableSize ∧
      frame.pageCount ≤ 4294967294)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- Why ownership gives no verdict. -/
inductive Gap where
  /-- The frame is outside `Frame.Admitted`. -/
  | geometry
  /-- Ownership holds in an auto-vacuum file, but the pointer-map entries
  (`checkPtrmap`, 83467–83489) and the largest-root field (84005–84022) that
  stock also checks there are not modelled. -/
  | pointerMapEntries
  deriving DecidableEq, Repr

inductive Verdict where
  | owned
  | invalid (diagnostics : List Diagnostic)
  | unsupported (gap : Gap)
  deriving DecidableEq, Repr

/-- Admission first; then any ownership diagnostic is `invalid`, even in an
auto-vacuum file; a clean auto-vacuum file is `unsupported`. -/
def classify (frame : Frame) (claims : Claims) : Verdict :=
  if ¬ frame.Admitted then .unsupported .geometry
  else match scan frame claims with
    | [] => if frame.header.autoVacuum then .unsupported .pointerMapEntries else .owned
    | diagnostics => .invalid diagnostics

end Silmaril.Formats.Sqlite.Integrity.Ownership
