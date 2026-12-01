module

public import Silmaril.Machine.PageData.IndepSpec.Defs

/-!
# Adjunction proofs for independent leaf specs

Longer proofs for the Galois connection between `specAbstract`/`specProd` and
the slot independence characterisation.
-/

public section

namespace Silmaril.Proofs.Machine.PageData.IndepSpec

open Silmaril.Machine.PageData

universe u

/-- Recovery: when all per-position specs are nonempty, the pointwise abstract of
    the product recovers the original spec.

    Proof: the `⊆` direction is `specAbstract_specProd_sub`.  For `⊇`, given
    `v ∈ P i` we build a witness sequence that places `v` at position `i` and
    chooses arbitrarily from each other `P j` via Classical choice. -/
theorem specAbstract_specProd_eq_of_all_nonempty {V : Type u} {k : Nat} {P : PosSpec V k}
    (hne : ∀ i, (P i).Nonempty) : specAbstract (specProd P) = P := by
  funext i; ext v
  constructor
  · exact fun ⟨seq, hseq, heq⟩ => heq ▸ hseq i
  · intro hv
    -- Witness: position i gets v; every other position j gets an arbitrary choice from P j.
    refine ⟨fun j => if j = i then v else (hne j).choose,
            fun j => ?_,
            by simp⟩
    -- Beta-reduce the lambda application before splitting the if-then-else.
    show (if j = i then v else (hne j).choose) ∈ P j
    split_ifs with h
    · rw [h]; exact hv
    · exact (hne j).choose_spec

/-- A slot set is independent if and only if it equals its independence closure. -/
theorem slotIndep_iff {α : Type u} {k : Nat} {s : SlotSet α k} :
    SlotIndep s ↔ slotIndepClosure s = s := by
  constructor
  · intro h
    ext seq
    exact ⟨h seq, fun hs i => ⟨seq, hs, rfl⟩⟩
  · intro h seq hall
    rw [← h]; exact hall

end Silmaril.Proofs.Machine.PageData.IndepSpec
