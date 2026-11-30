module
public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Tree.Walk

/-! # The table b-tree walker is exact for `TableTree`

`walk?` returns a tree exactly when the tree meets `TableTree`: it is sound
(every tree it returns meets the statement) and complete within the class (it
returns every tree that does). So a root has at most one such tree, and the
statement is decidable. `walk? = none` stays a non-claim, not a corruption
verdict.

Consequences for logical checks: an ordered tree's flattened rows (`rows`)
have strictly increasing, hence distinct, rowids across all leaves. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Tree

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

/-! ## Pages -/

/-- The page reader returns exactly the pages `PageAt` describes. -/
theorem readPage?_eq_some_iff (file : Bytes) (header : Header) (number : Nat) (page : TablePage) :
    readPage? file header number = some page ↔ PageAt file header number page :=
  Proofs.Formats.Sqlite.Integrity.Tree.readPage?_eq_some_iff ..

/-- A page has at most one meaning as a table b-tree page. -/
theorem PageAt.unique {file : Bytes} {header : Header} {number : Nat} {a b : TablePage}
    (ha : PageAt file header number a) (hb : PageAt file header number b) : a = b :=
  Option.some.inj
    (((readPage?_eq_some_iff ..).mpr ha).symm.trans ((readPage?_eq_some_iff ..).mpr hb))

/-! ## Order -/

/-- `sqliteOrderOk`, the transcription of `checkTreePage`'s rowid bookkeeping,
decides `BTree.Ordered` on every realized tree. -/
theorem sqliteOrderOk_iff {file : Bytes} {header : Header} {tree : BTree}
    (h : tree.At file header) : sqliteOrderOk tree = true ↔ tree.Ordered :=
  Proofs.Formats.Sqlite.Integrity.Tree.sqliteOrderOk_iff
    (Proofs.Formats.Sqlite.Integrity.Tree.shaped_of_at h)

/-! ## The walker -/

/-- Agreement: the walker returns exactly the trees the statement describes. -/
theorem walk?_eq_some_iff (file : Bytes) (header : Header) (root : Nat) (tree : BTree) :
    walk? file header root = some tree ↔ TableTree file header root tree :=
  Proofs.Formats.Sqlite.Integrity.Tree.walk?_eq_some_iff ..

/-- Soundness. -/
theorem TableTree.of_walk? {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : walk? file header root = some tree) : TableTree file header root tree :=
  (walk?_eq_some_iff ..).mp h

/-- Completeness within the class. -/
theorem TableTree.walk? {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : TableTree file header root tree) : Tree.walk? file header root = some tree :=
  (walk?_eq_some_iff ..).mpr h

/-- A root has at most one table tree. -/
theorem TableTree.unique {file : Bytes} {header : Header} {root : Nat} {a b : BTree}
    (ha : TableTree file header root a) (hb : TableTree file header root b) : a = b :=
  Option.some.inj (ha.walk?.symm.trans hb.walk?)

/-- When the walker finds nothing, no tree meets the statement. This is not a
corruption verdict: the statement is restricted to a class of files. -/
theorem walk?_eq_none_iff (file : Bytes) (header : Header) (root : Nat) :
    Tree.walk? file header root = none ↔ ∀ tree, ¬ TableTree file header root tree := by
  simp [← walk?_eq_some_iff, Option.eq_none_iff_forall_ne_some]

/-- Whether a root has a table tree is decidable, by running the walker. -/
instance (file : Bytes) (header : Header) (root : Nat) :
    Decidable (∃ tree, TableTree file header root tree) :=
  decidable_of_iff ((Tree.walk? file header root).isSome = true) <| by
    simp [Option.isSome_iff_exists, walk?_eq_some_iff]

/-! ## Consequences -/

/-- Rowids strictly increase across the flattened rows of all leaves: they
are ordered and unique in the whole tree, not only per leaf. -/
theorem TableTree.rowids_lt {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : TableTree file header root tree) :
    ((tree.rows.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) :=
  Proofs.Formats.Sqlite.Integrity.Tree.rows_lt
    (Proofs.Formats.Sqlite.Integrity.Tree.shaped_of_at h.realized) h.ordered

/-- The tree has at most `pageCount` pages. -/
theorem TableTree.pages_length_le {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : TableTree file header root tree) : tree.pages.length ≤ header.pageCount :=
  Proofs.Formats.Sqlite.Integrity.Tree.length_le_of_nodup h.nodup h.range

end Silmaril.Formats.Sqlite.Integrity.Tree
