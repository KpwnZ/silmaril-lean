module

public import Silmaril.Prelude.SparseTree.Defs
import Silmaril.Proofs.Prelude.SparseTree.Core

public section

namespace Silmaril.Prelude

universe u v

variable {α : Type u} {β : Type v}

namespace SparseTree

/-- `allVacant` leaves always read as `none`. -/
theorem getLeaf_allVacant (n : Nat) (i : Nat) :
    (SparseTree.allVacant α n).getLeaf i = none :=
  Proofs.Prelude.SparseTree.getLeaf_allVacant n i

/-- Get-after-set at the same in-bounds position returns the written value. -/
theorem getLeaf_setLeaf_self {h : Nat} (t : SparseTree α h) (i : Nat)
    (hi : i < 2 ^ h) (v : Option α) :
    (t.setLeaf i v).getLeaf i = v :=
  Proofs.Prelude.SparseTree.getLeaf_setLeaf_self t i hi v

/-- Get-after-set at a different position is unchanged. -/
theorem getLeaf_setLeaf_ne {h : Nat} (t : SparseTree α h) (i j : Nat) (v : Option α)
    (hne : i ≠ j) : (t.setLeaf i v).getLeaf j = t.getLeaf j :=
  Proofs.Prelude.SparseTree.getLeaf_setLeaf_ne t i j v hne

/-- `getLeaf` returns `none` for indices at or beyond capacity. -/
theorem getLeaf_ge {h : Nat} (t : SparseTree α h) (i : Nat) (hi : 2 ^ h ≤ i) :
    t.getLeaf i = none :=
  Proofs.Prelude.SparseTree.getLeaf_ge t i hi

/-- `setLeaf` is a structural no-op for indices at or beyond capacity. -/
theorem setLeaf_ge {h : Nat} (t : SparseTree α h) (i : Nat) (v : Option α)
    (hi : 2 ^ h ≤ i) : t.setLeaf i v = t :=
  Proofs.Prelude.SparseTree.setLeaf_ge t i v hi

/-- `map f` commutes with `getLeaf`. -/
theorem getLeaf_map (f : α → β) {h : Nat} (t : SparseTree α h) (i : Nat) :
    (t.map f).getLeaf i = (t.getLeaf i).map f :=
  Proofs.Prelude.SparseTree.getLeaf_map f t i

/-- `occupancy` marks occupied positions `true` and leaves vacant positions as `none`. -/
theorem getLeaf_occupancy {h : Nat} (t : SparseTree α h) (i : Nat) :
    t.occupancy.getLeaf i = (t.getLeaf i).map (fun _ => true) :=
  Proofs.Prelude.SparseTree.getLeaf_occupancy t i

/-- `ofFn f h offset` at in-bounds position `i` reads `f (offset + i)`. -/
theorem ofFn_getLeaf (f : Nat → Option α) (h offset i : Nat) (hi : i < 2 ^ h) :
    (SparseTree.ofFn f h offset).getLeaf i = f (offset + i) :=
  Proofs.Prelude.SparseTree.ofFn_getLeaf f h offset i hi

/-- `ofListAux items h offset` at in-bounds position `i` reads `items[offset + i]?`. -/
theorem ofListAux_getLeaf (items : List α) (h offset i : Nat) (hi : i < 2 ^ h) :
    (SparseTree.ofListAux items h offset).getLeaf i = items[offset + i]? :=
  Proofs.Prelude.SparseTree.ofListAux_getLeaf items h offset i hi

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

/-- Building a layout from a list of `Option` values and reading back recovers the list. -/
theorem toOptionList_ofOptionList (items : List (Option α)) :
    (Layout.ofOptionList items).toOptionList = items :=
  Proofs.Prelude.SparseTree.toOptionList_ofOptionList items

/-- The `Fin`-based accessor agrees with `lookup` on in-range positions. -/
theorem get_eq_lookup (l : Layout α) (i : Fin l.extent) :
    l.get i = match l.lookup i.val with
              | .pastEnd    => none
              | .vacant     => none
              | .occupied v => some v :=
  Proofs.Prelude.SparseTree.get_eq_lookup l i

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

/-- A position is in `occupiedPositions` iff it is occupied. -/
theorem occupiedPositions_mem_iff (l : Layout α) (i : Nat) :
    i ∈ l.occupiedPositions ↔ ∃ v, l.lookup i = .occupied v :=
  Proofs.Prelude.SparseTree.occupiedPositions_mem_iff l i

/-- A position is in `occupiedPositions` iff `IsOccupied`. -/
theorem occupiedPositions_mem_IsOccupied (l : Layout α) (i : Nat) :
    i ∈ l.occupiedPositions ↔ l.IsOccupied i :=
  Proofs.Prelude.SparseTree.occupiedPositions_mem_IsOccupied l i

/-- A position is past the end iff it equals or exceeds the extent. -/
theorem lookup_pastEnd_iff (l : Layout α) (i : Nat) :
    l.lookup i = .pastEnd ↔ l.extent ≤ i :=
  Proofs.Prelude.SparseTree.lookup_pastEnd_iff l i

end Layout

namespace FilledLayout

/-- Building a `FilledLayout` from a list and reading back via `toList` recovers the list. -/
theorem toList_ofList (items : List α) (d : α) :
    (FilledLayout.ofList items d).toList = items :=
  Proofs.Prelude.SparseTree.toList_ofList items d

/-- At a vacant in-range position, `FilledLayout.lookup` returns `default`. -/
theorem filledLayout_lookup_vacant (fl : FilledLayout α) (i : Nat)
    (hv : fl.toLayout.lookup i = .vacant) :
    fl.lookup i = some fl.default :=
  Proofs.Prelude.SparseTree.filledLayout_lookup_vacant fl i hv

/-- At an occupied position, `FilledLayout.lookup` returns `some v`. -/
theorem filledLayout_lookup_occupied (fl : FilledLayout α) (i : Nat) (v : α)
    (hv : fl.toLayout.lookup i = .occupied v) :
    fl.lookup i = some v :=
  Proofs.Prelude.SparseTree.filledLayout_lookup_occupied fl i v hv

/-- Past the end, `FilledLayout.lookup` returns `none`. -/
theorem filledLayout_lookup_pastEnd (fl : FilledLayout α) (i : Nat)
    (hv : fl.toLayout.lookup i = .pastEnd) :
    fl.lookup i = none :=
  Proofs.Prelude.SparseTree.filledLayout_lookup_pastEnd fl i hv

end FilledLayout

end Silmaril.Prelude
