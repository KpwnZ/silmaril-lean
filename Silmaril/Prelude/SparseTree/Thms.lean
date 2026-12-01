module

public import Silmaril.Prelude.SparseTree.Defs
import Silmaril.Proofs.Prelude.SparseTree.Core

public section

namespace Silmaril.Prelude

universe u

variable {α : Type u} {β : Type u}

namespace SparseTree

/-- `allVacant` leaves always read as `none`. -/
theorem getLeaf_allVacant (n : Nat) (i : Nat) :
    (SparseTree.allVacant α n).getLeaf i = none :=
  Proofs.Prelude.SparseTree.getLeaf_allVacant n i

/-- Get-after-set at the same position returns the written value. -/
theorem getLeaf_setLeaf_self {h : Nat} (t : SparseTree α h) (i : Nat) (v : Option α) :
    (t.setLeaf i v).getLeaf i = v :=
  Proofs.Prelude.SparseTree.getLeaf_setLeaf_self t i v

/-- Get-after-set at a different position is unchanged. -/
theorem getLeaf_setLeaf_ne {h : Nat} (t : SparseTree α h) (i j : Nat) (v : Option α)
    (hne : i ≠ j) : (t.setLeaf i v).getLeaf j = t.getLeaf j :=
  Proofs.Prelude.SparseTree.getLeaf_setLeaf_ne t i j v hne

/-- `map f` commutes with `getLeaf`. -/
theorem getLeaf_map (f : α → β) {h : Nat} (t : SparseTree α h) (i : Nat) :
    (t.map f).getLeaf i = (t.getLeaf i).map f :=
  Proofs.Prelude.SparseTree.getLeaf_map f t i

/-- `occupancy` marks occupied positions `true` and leaves vacant positions as `none`. -/
theorem getLeaf_occupancy {h : Nat} (t : SparseTree α h) (i : Nat) :
    t.occupancy.getLeaf i = (t.getLeaf i).map (fun _ => true) :=
  Proofs.Prelude.SparseTree.getLeaf_occupancy t i

/-- `ofListAux items h offset` at position `i` reads `items[offset + i]?`. -/
theorem ofListAux_getLeaf (items : List α) (h offset i : Nat) :
    (SparseTree.ofListAux items h offset).getLeaf i = items.get? (offset + i) :=
  Proofs.Prelude.SparseTree.ofListAux_getLeaf items h offset i

end SparseTree

namespace Layout

/-- `toOptionList` has length equal to `extent`. -/
theorem toOptionList_length (l : Layout α) :
    l.toOptionList.length = l.extent :=
  Proofs.Prelude.SparseTree.toOptionList_length l

/-- Building a layout from a list and reading it back gives `items.map some`:
    every position within the extent is occupied. -/
theorem toOptionList_ofList (items : List α) :
    (Layout.ofList items).toOptionList = items.map some :=
  Proofs.Prelude.SparseTree.toOptionList_ofList items

/-- `occupancyLayout` preserves the `pastEnd` state at every position. -/
theorem occupancyLayout_pastEnd (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .pastEnd ↔ l.lookup i = .pastEnd :=
  Proofs.Prelude.SparseTree.occupancyLayout_pastEnd l i

/-- `occupancyLayout` preserves the `vacant` state at every position. -/
theorem occupancyLayout_vacant (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .vacant ↔ l.lookup i = .vacant :=
  Proofs.Prelude.SparseTree.occupancyLayout_vacant l i

/-- `occupancyLayout` maps any `occupied v` to `occupied true`. -/
theorem occupancyLayout_occupied (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .occupied true ↔ ∃ v, l.lookup i = .occupied v :=
  Proofs.Prelude.SparseTree.occupancyLayout_occupied l i

end Layout

namespace FilledLayout

/-- Building a `FilledLayout` from a list and reading back via `toList` recovers the list. -/
theorem toList_ofList (items : List α) (d : α) :
    (FilledLayout.ofList items d).toList = items :=
  Proofs.Prelude.SparseTree.toList_ofList items d

end FilledLayout

end Silmaril.Prelude
