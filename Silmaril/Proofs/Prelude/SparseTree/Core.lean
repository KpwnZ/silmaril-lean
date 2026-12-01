module

public import Silmaril.Prelude.SparseTree.Defs
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

public section

namespace Silmaril.Proofs.Prelude.SparseTree

open Silmaril.Prelude (SparseTree Cell Layout FilledLayout minHeight minHeight_bound)

universe u v

variable {α : Type u} {β : Type v}

-- ---------------------------------------------------------------------------
-- SparseTree.allVacant
-- ---------------------------------------------------------------------------

theorem getLeaf_allVacant (n : Nat) (i : Nat) :
    (SparseTree.allVacant α n).getLeaf i = none := by
  induction n with
  | zero =>
    cases i with
    | zero     => simp [SparseTree.allVacant, SparseTree.getLeaf]
    | succ _k  => simp [SparseTree.allVacant, SparseTree.getLeaf]
  | succ _n _ => simp [SparseTree.allVacant, SparseTree.getLeaf]

-- ---------------------------------------------------------------------------
-- SparseTree.setLeaf / getLeaf : get-set agreement
-- ---------------------------------------------------------------------------

/-- Get-after-set at the **same** in-bounds position returns the written value. -/
theorem getLeaf_setLeaf_self {h : Nat} (t : SparseTree α h) (i : Nat)
    (hi : i < 2 ^ h) (v : Option α) :
    (t.setLeaf i v).getLeaf i = v := by
  induction h generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    cases t with | leaf _ => simp [SparseTree.setLeaf, SparseTree.getLeaf]
  | succ h ih =>
    cases t with
    | vacant =>
      by_cases hlt : i < 2 ^ h
      · simp only [SparseTree.setLeaf, hlt, ite_true]
        simp only [SparseTree.getLeaf, hlt, ite_true]
        exact ih (SparseTree.allVacant α h) i hlt
      · have hlt' : i - 2 ^ h < 2 ^ h := by simp only [Nat.pow_succ] at hi; omega
        simp only [SparseTree.setLeaf, hlt, ite_false, hi, ite_true]
        simp only [SparseTree.getLeaf, hlt, ite_false]
        exact ih (SparseTree.allVacant α h) (i - 2 ^ h) hlt'
    | node l r =>
      by_cases hlt : i < 2 ^ h
      · simp only [SparseTree.setLeaf, hlt, ite_true]
        simp only [SparseTree.getLeaf, hlt, ite_true]
        exact ih l i hlt
      · have hlt' : i - 2 ^ h < 2 ^ h := by simp only [Nat.pow_succ] at hi; omega
        simp only [SparseTree.setLeaf, hlt, ite_false, hi, ite_true]
        simp only [SparseTree.getLeaf, hlt, ite_false]
        exact ih r (i - 2 ^ h) hlt'

/-- Get-after-set at a **different** position is unchanged.
    No bounds requirement: out-of-range writes are no-ops. -/
theorem getLeaf_setLeaf_ne {h : Nat} (t : SparseTree α h) (i j : Nat) (v : Option α)
    (hne : i ≠ j) : (t.setLeaf i v).getLeaf j = t.getLeaf j := by
  induction h generalizing i j with
  | zero =>
    cases t with
    | leaf w =>
      cases i with
      | zero =>
        cases j with
        | zero     => exact absurd rfl hne
        | succ _m  => simp [SparseTree.setLeaf, SparseTree.getLeaf]
      | succ _k => simp [SparseTree.setLeaf]
  | succ h ih =>
    cases t with
    | vacant =>
      simp only [SparseTree.getLeaf]
      by_cases hlt : i < 2 ^ h
      · simp only [SparseTree.setLeaf, hlt, ite_true, SparseTree.getLeaf]
        by_cases hlt2 : j < 2 ^ h
        · simp only [hlt2, ite_true]
          rw [ih (SparseTree.allVacant α h) i j hne]
          exact getLeaf_allVacant h j
        · simp only [hlt2, ite_false]
          exact getLeaf_allVacant h (j - 2 ^ h)
      · -- i ≥ 2^h: split on whether i < 2^(h+1) (in-range right half) or out-of-capacity
        by_cases hlt2 : i < 2 ^ (h + 1)
        · simp only [SparseTree.setLeaf, hlt, ite_false, hlt2, ite_true, SparseTree.getLeaf]
          by_cases hltj : j < 2 ^ h
          · simp only [hltj, ite_true]
            exact getLeaf_allVacant h j
          · simp only [hltj, ite_false]
            have hne' : i - 2 ^ h ≠ j - 2 ^ h := by omega
            rw [ih (SparseTree.allVacant α h) (i - 2 ^ h) (j - 2 ^ h) hne']
            exact getLeaf_allVacant h (j - 2 ^ h)
        · -- i ≥ 2^(h+1): setLeaf is a no-op, .vacant stays .vacant
          simp only [SparseTree.setLeaf, hlt, ite_false, hlt2, ite_false, SparseTree.getLeaf]
    | node l r =>
      by_cases hlt : i < 2 ^ h
      · simp only [SparseTree.setLeaf, hlt, ite_true, SparseTree.getLeaf]
        by_cases hlt2 : j < 2 ^ h
        · simp only [hlt2, ite_true]; exact ih l i j hne
        · simp only [hlt2, ite_false]
      · -- i ≥ 2^h: split on whether i < 2^(h+1) (in-range right half) or out-of-capacity
        by_cases hlt2 : i < 2 ^ (h + 1)
        · simp only [SparseTree.setLeaf, hlt, ite_false, hlt2, ite_true, SparseTree.getLeaf]
          by_cases hltj : j < 2 ^ h
          · simp only [hltj, ite_true]
          · simp only [hltj, ite_false]; exact ih r (i - 2 ^ h) (j - 2 ^ h) (by omega)
        · -- i ≥ 2^(h+1): setLeaf is a no-op, .node l r stays unchanged
          simp only [SparseTree.setLeaf, hlt, ite_false, hlt2, ite_false]

-- ---------------------------------------------------------------------------
-- Capacity bounds: getLeaf and setLeaf at out-of-range positions
-- ---------------------------------------------------------------------------

/-- `getLeaf` returns `none` for indices at or beyond capacity. -/
theorem getLeaf_ge {h : Nat} (t : SparseTree α h) (i : Nat) (hi : 2 ^ h ≤ i) :
    t.getLeaf i = none := by
  induction h generalizing i with
  | zero =>
    cases t with | leaf v =>
      cases i with
      | zero     => simp [Nat.pow_zero] at hi
      | succ _k  => simp [SparseTree.getLeaf]
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    have hge : ¬ i < 2 ^ h := by omega
    cases t with
    | vacant => simp [SparseTree.getLeaf]
    | node l r =>
      simp only [SparseTree.getLeaf, hge, ite_false]
      exact ih r (i - 2 ^ h) (by omega)

/-- `setLeaf` is a structural no-op for indices at or beyond capacity. -/
theorem setLeaf_ge {h : Nat} (t : SparseTree α h) (i : Nat) (v : Option α)
    (hi : 2 ^ h ≤ i) : t.setLeaf i v = t := by
  induction h generalizing i with
  | zero =>
    cases t with | leaf w =>
      cases i with
      | zero     => simp [Nat.pow_zero] at hi
      | succ _k  => simp [SparseTree.setLeaf]
  | succ h _ih =>
    have hge2 : ¬ i < 2 ^ (h + 1) := by omega
    have hge  : ¬ i < 2 ^ h        := by rw [Nat.pow_succ] at hi; omega
    cases t with
    | vacant   => simp only [SparseTree.setLeaf, hge, ite_false, hge2, ite_false]
    | node l r => simp only [SparseTree.setLeaf, hge, ite_false, hge2, ite_false]

-- ---------------------------------------------------------------------------
-- SparseTree.map / occupancy
-- ---------------------------------------------------------------------------

theorem getLeaf_map (f : α → β) {h : Nat} (t : SparseTree α h) (i : Nat) :
    (t.map f).getLeaf i = (t.getLeaf i).map f := by
  induction h generalizing i with
  | zero =>
    cases t with | leaf v =>
      cases i with
      | zero     => simp [SparseTree.map, SparseTree.getLeaf]
      | succ _k  => simp [SparseTree.map, SparseTree.getLeaf]
  | succ h ih =>
    cases t with
    | vacant => simp [SparseTree.map, SparseTree.getLeaf]
    | node l r =>
      simp only [SparseTree.map, SparseTree.getLeaf]
      by_cases hlt : i < 2 ^ h
      · simp only [hlt, ite_true]; exact ih l i
      · simp only [hlt, ite_false]; exact ih r (i - 2 ^ h)

theorem getLeaf_occupancy {h : Nat} (t : SparseTree α h) (i : Nat) :
    t.occupancy.getLeaf i = (t.getLeaf i).map (fun _ => true) := by
  induction h generalizing i with
  | zero =>
    cases t with | leaf v =>
      cases i with
      | zero     => simp [SparseTree.occupancy, SparseTree.getLeaf]
      | succ _k  => simp [SparseTree.occupancy, SparseTree.getLeaf]
  | succ h ih =>
    cases t with
    | vacant => simp [SparseTree.occupancy, SparseTree.getLeaf]
    | node l r =>
      simp only [SparseTree.occupancy, SparseTree.getLeaf]
      by_cases hlt : i < 2 ^ h
      · simp only [hlt, ite_true]; exact ih l i
      · simp only [hlt, ite_false]; exact ih r (i - 2 ^ h)

-- ---------------------------------------------------------------------------
-- SparseTree.ofFn / ofListAux
-- ---------------------------------------------------------------------------

/-- `ofFn f h offset` at in-bounds position `i` reads `f (offset + i)`. -/
theorem ofFn_getLeaf (f : Nat → Option α) (h offset i : Nat) (hi : i < 2 ^ h) :
    (SparseTree.ofFn f h offset).getLeaf i = f (offset + i) := by
  induction h generalizing offset i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [SparseTree.ofFn, SparseTree.getLeaf]
  | succ h ih =>
    simp only [SparseTree.ofFn, SparseTree.getLeaf]
    by_cases hlt : i < 2 ^ h
    · simp only [hlt, ite_true]; exact ih offset i hlt
    · have hlt' : i - 2 ^ h < 2 ^ h := by simp only [Nat.pow_succ] at hi; omega
      simp only [hlt, ite_false]
      have heq : offset + i = (offset + 2 ^ h) + (i - 2 ^ h) := by omega
      rw [heq]; exact ih (offset + 2 ^ h) (i - 2 ^ h) hlt'

/-- `ofListAux items h offset` at in-bounds position `i` reads `items[offset + i]?`. -/
theorem ofListAux_getLeaf (items : List α) (h offset i : Nat) (hi : i < 2 ^ h) :
    (SparseTree.ofListAux items h offset).getLeaf i = items[offset + i]? :=
  ofFn_getLeaf _ h offset i hi

-- ---------------------------------------------------------------------------
-- Layout round-trip
-- ---------------------------------------------------------------------------

theorem toOptionList_length (l : Layout α) :
    l.toOptionList.length = l.extent := by
  simp [Layout.toOptionList]

theorem toOptionList_ofList (items : List α) :
    (Layout.ofList items).toOptionList = items.map some := by
  apply List.ext_getElem (by simp [Layout.toOptionList, Layout.ofList])
  intro i _hi1 hi2
  simp only [Layout.toOptionList, Layout.ofList, List.getElem_map, List.getElem_range] at *
  have hlt : i < items.length := by simpa using hi2
  have hhi : i < 2 ^ minHeight items.length := calc
    i < items.length := hlt
    _ ≤ _ := minHeight_bound _
  have heq := ofListAux_getLeaf items (minHeight items.length) 0 i hhi
  rw [heq, Nat.zero_add]
  exact List.getElem?_eq_getElem hlt

theorem toOptionList_ofOptionList (items : List (Option α)) :
    (Layout.ofOptionList items).toOptionList = items := by
  apply List.ext_getElem (by simp [Layout.toOptionList, Layout.ofOptionList])
  intro i _hi1 hi2
  simp only [Layout.toOptionList, Layout.ofOptionList, SparseTree.ofOptionListAux,
             List.getElem_map, List.getElem_range] at *
  have hlt : i < items.length := by simpa using hi2
  have hhi : i < 2 ^ minHeight items.length := calc
    i < items.length := hlt
    _ ≤ _             := minHeight_bound _
  have heq := ofFn_getLeaf (fun j => (items[j]?).join) (minHeight items.length) 0 i hhi
  simp only [Nat.zero_add] at heq
  rw [heq, List.getElem?_eq_getElem hlt]
  cases items[i] <;> rfl

-- ---------------------------------------------------------------------------
-- FilledLayout round-trip
-- ---------------------------------------------------------------------------

private theorem filledLayout_lookup_lt (items : List α) (d : α) (i : Nat)
    (hi : i < items.length) :
    (FilledLayout.ofList items d).lookup i = some (items[i]'hi) := by
  simp only [FilledLayout.lookup, FilledLayout.ofList, Layout.lookup, Layout.ofList]
  simp only [hi, ite_true]
  have hhi : i < 2 ^ minHeight items.length := calc
    i < items.length := hi
    _ ≤ _ := minHeight_bound _
  have heq := ofListAux_getLeaf items (minHeight items.length) 0 i hhi
  rw [heq, Nat.zero_add, List.getElem?_eq_getElem hi]

theorem toList_ofList (items : List α) (d : α) :
    (FilledLayout.ofList items d).toList = items := by
  apply List.ext_getElem
  · simp [FilledLayout.toList, FilledLayout.ofList, Layout.ofList]
  · intro i _hi1 hi2
    have hlt : i < items.length := by simpa [FilledLayout.toList, FilledLayout.ofList, Layout.ofList]
    simp only [FilledLayout.toList, List.getElem_map, List.getElem_range]
    rw [filledLayout_lookup_lt items d i hlt]

-- ---------------------------------------------------------------------------
-- Layout.get / Fin adapter law
-- ---------------------------------------------------------------------------

/-- The `Fin`-based accessor agrees with `lookup` on in-range positions. -/
theorem get_eq_lookup (l : Layout α) (i : Fin l.extent) :
    l.get i = match l.lookup i.val with
              | .pastEnd    => none  -- impossible
              | .vacant     => none
              | .occupied v => some v := by
  simp only [Layout.get, Layout.lookup]
  have hi : i.val < l.extent := i.isLt
  simp only [hi, ite_true]
  cases h : l.tree.getLeaf i.val <;> simp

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
  by_cases hi : i < l.extent
  · simp only [hi, ite_true]
    cases l.tree.getLeaf i <;> simp
  · simp only [hi, ite_false]

theorem occupancyLayout_pastEnd (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .pastEnd ↔ l.lookup i = .pastEnd := by
  rw [lookup_occupancyLayout]; cases l.lookup i <;> simp

theorem occupancyLayout_vacant (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .vacant ↔ l.lookup i = .vacant := by
  rw [lookup_occupancyLayout]; cases l.lookup i <;> simp

theorem occupancyLayout_occupied (l : Layout α) (i : Nat) :
    l.occupancyLayout.lookup i = .occupied true ↔ ∃ v, l.lookup i = .occupied v := by
  rw [lookup_occupancyLayout]
  cases l.lookup i <;> simp

-- ---------------------------------------------------------------------------
-- Layout.occupiedPositions membership
-- ---------------------------------------------------------------------------

/-- A position is in `occupiedPositions` iff it is occupied. -/
theorem occupiedPositions_mem_iff (l : Layout α) (i : Nat) :
    i ∈ l.occupiedPositions ↔ ∃ v, l.lookup i = .occupied v := by
  simp only [Layout.occupiedPositions, List.mem_filter, List.mem_range, Layout.lookup]
  constructor
  · intro ⟨hi, hm⟩
    simp only [hi, ite_true] at hm
    cases h : l.tree.getLeaf i with
    | none   => simp [h] at hm
    | some v => exact ⟨v, by simp only [hi, ite_true]⟩
  · intro ⟨v, hv⟩
    by_cases hi : i < l.extent
    · simp only [hi, ite_true] at hv
      refine ⟨hi, ?_⟩
      cases h : l.tree.getLeaf i with
      | none   => simp [h] at hv
      | some _ => simp only [hi, ite_true]
    · simp only [hi, ite_false] at hv
      cases hv

-- ---------------------------------------------------------------------------
-- Layout.lookup pastEnd iff
-- ---------------------------------------------------------------------------

/-- A position is past the end iff it equals or exceeds the extent. -/
theorem lookup_pastEnd_iff (l : Layout α) (i : Nat) :
    l.lookup i = .pastEnd ↔ l.extent ≤ i := by
  simp only [Layout.lookup]
  constructor
  · intro h
    by_cases hi : i < l.extent
    · simp only [hi, ite_true] at h
      cases hl : l.tree.getLeaf i with
      | none   => simp [hl] at h
      | some _ => simp [hl] at h
    · omega
  · intro h
    have hle : ¬ i < l.extent := by omega
    simp [hle]

-- ---------------------------------------------------------------------------
-- FilledLayout default agreement
-- ---------------------------------------------------------------------------

/-- At a vacant in-range position, `FilledLayout.lookup` returns `default`. -/
theorem filledLayout_lookup_vacant (fl : FilledLayout α) (i : Nat)
    (hv : fl.toLayout.lookup i = .vacant) :
    fl.lookup i = some fl.default := by
  simp [FilledLayout.lookup, hv]

/-- At an occupied position, `FilledLayout.lookup` returns `some v`. -/
theorem filledLayout_lookup_occupied (fl : FilledLayout α) (i : Nat) (v : α)
    (hv : fl.toLayout.lookup i = .occupied v) :
    fl.lookup i = some v := by
  simp [FilledLayout.lookup, hv]

/-- Past the end, `FilledLayout.lookup` returns `none`. -/
theorem filledLayout_lookup_pastEnd (fl : FilledLayout α) (i : Nat)
    (hv : fl.toLayout.lookup i = .pastEnd) :
    fl.lookup i = none := by
  simp [FilledLayout.lookup, hv]

-- ---------------------------------------------------------------------------
-- Layout.IsOccupied
-- ---------------------------------------------------------------------------

/-- Convenience restatement of `occupiedPositions_mem_iff` using `IsOccupied`. -/
theorem occupiedPositions_mem_IsOccupied (l : Layout α) (i : Nat) :
    i ∈ l.occupiedPositions ↔ l.IsOccupied i :=
  occupiedPositions_mem_iff l i

-- ---------------------------------------------------------------------------
-- Checked example: occupied zero vs vacant vs past end
-- ---------------------------------------------------------------------------

section Example

private def exLayout : Layout Nat :=
  { height  := 1
    extent  := 2
    tree    := .node (.leaf (some 0)) (.leaf none)
    hExtent := by decide }

-- slot 0: occupied with value 0
example : exLayout.lookup 0 = .occupied 0 := by decide
-- slot 1: within extent but no value stored (vacant)
example : exLayout.lookup 1 = .vacant      := by decide
-- slot 2: past the logical extent
example : exLayout.lookup 2 = .pastEnd     := by decide

private def exFilled : FilledLayout Nat :=
  { exLayout with default := 42 }

-- occupied → returns stored value
example : exFilled.lookup 0 = some 0  := by decide
-- vacant   → returns named default
example : exFilled.lookup 1 = some 42 := by decide
-- past end → none
example : exFilled.lookup 2 = none    := by decide

private def exOcc : Layout Bool := exLayout.occupancyLayout

-- occupancy mirrors the three-state distinction
example : exOcc.lookup 0 = .occupied true := by decide
example : exOcc.lookup 1 = .vacant        := by decide
example : exOcc.lookup 2 = .pastEnd       := by decide

end Example

end Silmaril.Proofs.Prelude.SparseTree
