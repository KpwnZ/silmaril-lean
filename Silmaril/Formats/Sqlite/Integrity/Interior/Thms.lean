module
public import Silmaril.Formats.Sqlite.Integrity.Interior.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Interior.Read

/-! # The interior reader is exact for the interior layout contract

`read?` returns a node exactly when the node satisfies `NodeAt`: it is sound
(every node it returns meets the contract) and complete (it returns every node
that does), so the contract has at most one witness per page and is decidable.
The same holds cell by cell (`readCell?_eq_some_iff`) and key by key
(`readKey?_eq_some_iff`). -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Interior

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

theorem readKey?_eq_some_iff (usable : File.View) (usableSize : Nat) (kind : LeafKind)
    (start keyEnd : Nat) (key : Key) :
    readKey? usable usableSize kind start = some (keyEnd, key) ↔
      KeyAt usable usableSize kind start keyEnd key :=
  Proofs.Formats.Sqlite.Integrity.Interior.readKey?_eq_some_iff ..

theorem readCell?_eq_some_iff (usable : File.View) (usableSize : Nat) (kind : LeafKind)
    (offset : Nat) (cell : Cell) :
    readCell? usable usableSize kind offset = some cell ↔
      cell.offset = offset ∧ CellAt usable usableSize kind cell :=
  Proofs.Formats.Sqlite.Integrity.Interior.readCell?_eq_some_iff ..

/-- Agreement: the reader returns exactly the nodes the contract describes. -/
theorem read?_eq_some_iff (page : File.View) (usableSize number : Nat) (node : Node) :
    read? page usableSize number = some node ↔ NodeAt page usableSize number node :=
  Proofs.Formats.Sqlite.Integrity.Interior.read?_eq_some_iff ..

/-- Soundness: a node the reader returns meets the contract. -/
theorem NodeAt.of_read? {page : File.View} {usableSize number : Nat} {node : Node}
    (h : read? page usableSize number = some node) : NodeAt page usableSize number node :=
  (read?_eq_some_iff ..).mp h

/-- Completeness: the reader returns every node that meets the contract. -/
theorem NodeAt.read? {page : File.View} {usableSize number : Nat} {node : Node}
    (h : NodeAt page usableSize number node) : Interior.read? page usableSize number = some node :=
  (read?_eq_some_iff ..).mpr h

/-- A page has at most one interior node. -/
theorem NodeAt.unique {page : File.View} {usableSize number : Nat} {a b : Node}
    (ha : NodeAt page usableSize number a) (hb : NodeAt page usableSize number b) : a = b :=
  Option.some.inj (ha.read?.symm.trans hb.read?)

/-- When the reader finds nothing, no node meets the contract. -/
theorem read?_eq_none_iff (page : File.View) (usableSize number : Nat) :
    Interior.read? page usableSize number = none ↔ ∀ node, ¬ NodeAt page usableSize number node := by
  simp [← read?_eq_some_iff, Option.eq_none_iff_forall_ne_some]

instance (page : File.View) (usableSize number : Nat) (node : Node) :
    Decidable (NodeAt page usableSize number node) :=
  decidable_of_iff _ (read?_eq_some_iff page usableSize number node)

end Silmaril.Formats.Sqlite.Integrity.Interior
