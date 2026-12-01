module

public import Silmaril.Machine.PageData.IndepSpec.Defs
public import Silmaril.Machine.PageData.Thms
import Silmaril.Proofs.Machine.PageData.IndepSpec.Adjunction

/-!
# Independent Leaf Spec Laws

Galois-connection properties, recovery, zero-position, and sparse-slot theorems
for `specAbstract`, `specProd`, and `SlotIndep`.

## Summary

| Theorem | Statement |
|---------|-----------|
| `specAbstract_mono` | Smaller set → smaller per-position specs |
| `mem_specAbstract` | Member sequence's value lies in its per-position spec |
| `subset_specProd_specAbstract` | Every set is contained in its pointwise product |
| `specAbstract_specProd_sub` | Abstract of product is a subset of the original spec |
| `specAbstract_specProd_eq_of_all_nonempty` | Recovery: equality when all specs are nonempty |
| `specProd_specAbstract_eq_iff_indep` | Exactness: equality iff the PageSet is independent |
| `specProd_ne_of_not_indep` | Non-independent sets are strictly over-approximated |
| `specProd_fin_zero` | Zero positions: product is `Set.univ` (vacuously satisfied) |
| `specProd_specAbstract_fin_zero` | Corollary: any set closes to `Set.univ` at `k = 0` |
| `specProd_empty_spec_eq_empty` | Empty per-position spec yields empty product |
| `SlotIndep_iff` | Slot independence iff slot set equals its independence closure |

The two rfl theorems in `Defs` connect the new API to the existing dense PageData:
`specAbstract_eq_proj` and `specProd_specAbstract_eq_indepClosure`.

The non-independence witness comes from `correlated_exists` in `PageData.Thms`
(the two-page diagonal example); `specProd_ne_of_not_indep` applies it here.
-/

@[expose] public section

namespace Silmaril.Machine.PageData

universe u

variable {V : Type u} {k : Nat}

/-! ### Monotonicity and membership -/

/-- Pointwise abstraction is monotone: a smaller set has smaller per-position specs. -/
theorem specAbstract_mono {s t : Set (Fin k → V)} (h : s ⊆ t) (i : Fin k) :
    specAbstract s i ⊆ specAbstract t i :=
  fun _ ⟨seq, hs, heq⟩ => ⟨seq, h hs, heq⟩

/-- Each position's value in a member sequence lies in its per-position spec. -/
theorem mem_specAbstract {s : Set (Fin k → V)} {seq : Fin k → V} (hs : seq ∈ s) (i : Fin k) :
    seq i ∈ specAbstract s i :=
  ⟨seq, hs, rfl⟩

/-! ### Galois connection -/

/-- Every set is contained in the product of its per-position specs (overapproximation). -/
theorem subset_specProd_specAbstract (s : Set (Fin k → V)) :
    s ⊆ specProd (specAbstract s) :=
  fun _ hs i => mem_specAbstract hs i

/-- The abstract of a product is a subset of the original spec family (underapproximation). -/
theorem specAbstract_specProd_sub {P : PosSpec V k} (i : Fin k) :
    specAbstract (specProd P) i ⊆ P i :=
  fun _ ⟨_, hseq, heq⟩ => heq ▸ hseq i

/-- Recovery: when all per-position specs are nonempty, the pointwise abstract of the
    product recovers the original spec.  Requires Classical choice to pick values at
    positions other than the witness position. -/
theorem specAbstract_specProd_eq_of_all_nonempty {P : PosSpec V k}
    (hne : ∀ i, (P i).Nonempty) : specAbstract (specProd P) = P :=
  Proofs.Machine.PageData.IndepSpec.specAbstract_specProd_eq_of_all_nonempty hne

/-! ### Exactness for PageSet -/

/-- The product of per-page specs equals the original set iff the set is independent.
    This reuses the exactness structure already in `PageData.Thms`; the diagonal
    example from `correlated_exists` demonstrates that strict over-approximation occurs
    for non-independent sets. -/
theorem specProd_specAbstract_eq_iff_indep {n k : Nat} {s : PageSet n k} :
    specProd (specAbstract s) = s ↔ Indep s := by
  rw [specProd_specAbstract_eq_indepClosure]
  exact eq_comm.trans indep_iff_eq_indepClosure.symm

/-- A non-independent set is strictly over-approximated by the pointwise product.
    The two-page diagonal `correlated_exists` from `PageData.Thms` is a concrete witness. -/
theorem specProd_ne_of_not_indep {n k : Nat} {s : PageSet n k} (h : ¬ Indep s) :
    specProd (specAbstract s) ≠ s :=
  fun heq => h (specProd_specAbstract_eq_iff_indep.mp heq)

/-! ### Zero positions and empty specs -/

/-- With zero positions the product is `Set.univ`: the universal quantifier over `Fin 0`
    is vacuously true, so every sequence satisfies the spec.  In particular the empty
    exact set closes to the singleton `{Fin.elim0}` (the unique empty collection). -/
theorem specProd_fin_zero (P : PosSpec V 0) : specProd P = Set.univ := by
  ext _
  exact ⟨fun _ => Set.mem_univ _, fun _ i => i.elim0⟩

/-- Corollary: at zero positions any set's independence closure is `Set.univ = {Fin.elim0}`. -/
theorem specProd_specAbstract_fin_zero (s : Set (Fin 0 → V)) :
    specProd (specAbstract s) = Set.univ :=
  specProd_fin_zero _

/-- A per-position spec with an empty component has an empty product: no sequence can
    satisfy the vacuous requirement at the empty component. -/
theorem specProd_empty_spec_eq_empty {P : PosSpec V k} {i : Fin k} (hi : P i = ∅) :
    specProd P = ∅ := by
  ext seq
  constructor
  · intro hseq
    have := hseq i; rw [hi] at this; exact this
  · intro h; exact h.elim

/-! ### Sparse slots -/

/-- A slot set is independent if and only if it equals its independence closure. -/
theorem SlotIndep_iff {α : Type u} {k : Nat} {s : SlotSet α k} :
    SlotIndep s ↔ slotIndepClosure s = s :=
  Proofs.Machine.PageData.IndepSpec.slotIndep_iff

end Silmaril.Machine.PageData
