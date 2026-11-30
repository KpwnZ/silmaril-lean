module

public import Silmaril.Languages.Starlark.Lists.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists

theorem range_contains_iff (span : RangeValue) (value : Int) :
    span.contains value = true ↔ ∃ offset : Nat, offset < span.length ∧ span.atOffset offset = value := by
  simp only [RangeValue.contains, decide_eq_true_eq]
  constructor
  · rintro ⟨aligned, nonnegative, inside⟩
    let offset := (value - span.start) / span.step
    have cast : (offset.toNat : Int) = offset := Int.toNat_of_nonneg nonnegative
    refine ⟨offset.toNat, ?_, ?_⟩
    · omega
    · rw [RangeValue.atOffset, cast]
      have point := Int.ediv_mul_cancel_of_emod_eq_zero aligned
      change offset * span.step = value - span.start at point
      omega
  · rintro ⟨offset, inside, rfl⟩
    have distance : span.start + (offset : Int) * span.step - span.start = (offset : Int) * span.step := by omega
    rw [RangeValue.atOffset, distance, Int.mul_emod_left, Int.mul_ediv_cancel _ span.nonzero]
    exact ⟨rfl, by omega, by omega⟩

end Silmaril.Proofs.Languages.Starlark.Lists
