module

public import Silmaril.Prelude.SparseTree.Defs
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

public section

namespace Silmaril.Proofs.Prelude.SparseTree

open Silmaril.Prelude (SparseTree Cell Layout FilledLayout)

universe u

variable {α : Type u} {β : Type u}

-- ---------------------------------------------------------------------------
-- SparseTree.allVacant
-- ---------------------------------------------------------------------------

theorem getLeaf_allVacant (n : Nat) (i : Nat) :
    (SparseTree.allVacant α n).getLeaf i = none := by
  induction n with
  | zero     => simp [SparseTree.allVacant, SparseTree.getLeaf]
  | succ _n _ => simp [SparseTree.allVacant, SparseTree.getLeaf]

-- ---------------------------------------------------------------------------
-- SparseTree.setLeaf / getLeaf : get-set agreement
-- ---------------------------------------------------------------------------

theorem getLeaf_setLeaf_self {h : Nat} (t : SparseTree α h) (i : Nat) (v : Option α) :
    (t.setLeaf i v).getLeaf i = v := by
  induction h generalizing t i with
  | zero =>
    cases t
    simp [SparseTree.setLeaf, SparseTree.getLeaf]
  | succ h ih =>
    cases t with
    | vacant =>
      simp only [SparseTree.setLeaf]
      split_ifs with hlt
      · simp only [SparseTree.getLeaf, if_pos hlt]
        exact ih (SparseTree.allVacant α h) i v
      · simp only [SparseTree.getLeaf, if_neg hlt]
        exact ih (SparseTree.allVacant α h) (i - 2 ^ h) v
    | node l r =>
      simp only [SparseTree.setLeaf]
      split_ifs with hlt
      · simp only [SparseTree.getLeaf, if_pos hlt]
        exact ih l i v
      · simp only [SparseTree.getLeaf, if_neg hlt]
        exact ih r (i - 2 ^ h) v

theorem getLeaf_setLeaf_ne {h : Nat} (t : SparseTree α h) (i j : Nat) (v : Option α)
    (hne : i ≠ j) : (t.setLeaf i v).getLeaf j = t.getLeaf j := by
  induction h generalizing t i j with
  | zero =>
    cases t
    simp [SparseTree.setLeaf, SparseTree.getLeaf, hne]
  | succ h ih =>
    cases t with
    | vacant =>
      -- Both sides compute to `none`; we show each branch individually.
      simp only [SparseTree.getLeaf]  -- RHS = none (vacant)
      simp only [SparseTree.setLeaf]
      split_ifs with hlt
      · -- i < 2^h: setLeaf result is .node (setLeaf left i v) .vacant
        simp only [SparseTree.getLeaf]
        split_ifs with hlt2
        · -- j < 2^h: left branch
          rw [ih (SparseTree.allVacant α h) i j v hne, getLeaf_allVacant]
        · -- j ≥ 2^h: right branch (.vacant)
          simp [SparseTree.getLeaf]
      · -- i ≥ 2^h: setLeaf result is .node .vacant (setLeaf right (i-2^h) v)
        simp only [SparseTree.getLeaf]
        split_ifs with hlt2
        · -- j < 2^h: left branch (.vacant)
          simp [SparseTree.getLeaf]
        · -- j ≥ 2^h: right branch
          have hne' : i - 2 ^ h ≠ j - 2 ^ h := by omega
          rw [ih (SparseTree.allVacant α h) (i - 2 ^ h) (j - 2 ^ h) v hne',
              getLeaf_allVacant]
    | node l r =>
      simp only [SparseTree.setLeaf]
      split_ifs with hlt
      · -- i < 2^h
        simp only [SparseTree.getLeaf]
        split_ifs with hlt2
        · -- j < 2^h: both go left
          exact ih l i j v hne
        · -- j ≥ 2^h: j goes right, right unchanged
          rfl
      · -- i ≥ 2^h
        simp only [SparseTree.getLeaf]
        split_ifs with hlt2
        · -- j < 2^h: left unchanged
          rfl
        · -- j ≥ 2^h: both go right
          exact ih r (i - 2 ^ h) (j - 2 ^ h) v (by omega)

-- ---------------------------------------------------------------------------
-- SparseTree.map / occupancy
-- ---------------------------------------------------------------------------

theorem getLeaf_map (f : α → β) {h : Nat} (t : SparseTree α h) (i : Nat) :
    (t.map f).getLeaf i = (t.getLeaf i).map f := by
  induction h generalizing t i with
  | zero =>
    cases t
    simp [SparseTree.map, SparseTree.getLeaf]
  | succ h ih =>
    cases t with
    | vacant => simp [SparseTree.map, SparseTree.getLeaf]
    | node l r =>
      simp only [SparseTree.map, SparseTree.getLeaf]
      split_ifs
      · exact ih l _
      · exact ih r _

theorem getLeaf_occupancy {h : Nat} (t : SparseTree α h) (i : Nat) :
    t.occupancy.getLeaf i = (t.getLeaf i).map (fun _ => true) :=
  getLeaf_map (fun _ => true) t i

-- ---------------------------------------------------------------------------
-- SparseTree.ofListAux
-- ---------------------------------------------------------------------------

theorem ofListAux_getLeaf (items : List α) (h offset i : Nat) :
    (SparseTree.ofListAux items h offset).getLeaf i = items.get? (offset + i) := by
  induction h generalizing offset i with
  | zero =>
    simp [SparseTree.ofListAux, SparseTree.getLeaf]
  | succ h ih =>
    simp only [SparseTree.ofListAux, SparseTree.getLeaf]
    split_ifs with hlt
    · rw [ih]; congr 1; omega
    · rw [ih]; congr 1; omega

-- ---------------------------------------------------------------------------
-- Layout round-trip
-- ---------------------------------------------------------------------------

theorem toOptionList_length (l : Layout α) :
    l.toOptionList.length = l.extent := by
  simp [Layout.toOptionList]

theorem toOptionList_ofList (items : List α) :
    (Layout.ofList items).toOptionList = items.map some := by
  apply List.ext_getElem (by simp [Layout.toOptionList, Layout.ofList])
  intro i hi1 hi2
  simp only [Layout.toOptionList, Layout.ofList, List.getElem_map,
             List.getElem_range, List.length_map] at *
  rw [ofListAux_getLeaf, Nat.zero_add]
  exact List.getElem?_lt (by simpa using hi2)

-- ---------------------------------------------------------------------------
-- FilledLayout round-trip
-- ---------------------------------------------------------------------------

private theorem filledLayout_lookup_lt (items : List α) (d : α) (i : Nat)
    (hi : i < items.length) :
    (FilledLayout.ofList items d).lookup i = some (items[i]'hi) := by
  simp only [FilledLayout.lookup, FilledLayout.ofList, Layout.lookup, Layout.ofList]
  rw [if_pos hi, ofListAux_getLeaf, Nat.zero_add]
  simp [List.getElem?_lt hi]

theorem toList_ofList (items : List α) (d : α) :
    (FilledLayout.ofList items d).toList = items := by
  apply List.ext_getElem (by simp [FilledLayout.toList, FilledLayout.ofList, Layout.ofList])
  intro i hi1 hi2
  simp only [FilledLayout.toList, List.getElem_map, List.getElem_range,
             FilledLayout.ofList, Layout.ofList] at *
  have hlt : i < items.length := by simpa using hi2
  simp [filledLayout_lookup_lt items d i hlt]

-- ---------------------------------------------------------------------------
-- Occupancy layout laws
-- ---------------------------------------------------------------------------

private theorem lookup_occupancyLayout (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i =
      match l.lookup i with
      | .pastEnd    => .pastEnd
      | .vacant     => .vacant
      | .occupied _ => .occupied true := by
  simp only [Layout.occupancyLayout, Layout.lookup, getLeaf_occupancy]
  by_cases hi : i < l.extent <;> simp [hi]
  cases h : l.tree.getLeaf i <;> simp_all

theorem occupancyLayout_pastEnd (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .pastEnd ↔ l.lookup i = .pastEnd := by
  rw [lookup_occupancyLayout]
  cases l.lookup i <;> simp

theorem occupancyLayout_vacant (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .vacant ↔ l.lookup i = .vacant := by
  rw [lookup_occupancyLayout]
  cases l.lookup i <;> simp

theorem occupancyLayout_occupied (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .occupied true ↔ ∃ v, l.lookup i = .occupied v := by
  rw [lookup_occupancyLayout]
  cases h : l.lookup i <;> simp [h]
  exact ⟨_, rfl⟩

end Silmaril.Proofs.Prelude.SparseTree
