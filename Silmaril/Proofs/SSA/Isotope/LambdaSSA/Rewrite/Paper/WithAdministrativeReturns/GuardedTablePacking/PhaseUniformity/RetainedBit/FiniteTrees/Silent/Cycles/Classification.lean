module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Defs
import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

theorem orbit_shift_proof (t : Table K m) {s v : State K} (h : t.silentStep s = .inr v) (n : Nat) :
    t.orbit s (n+1) = t.orbit v n := by
  simp only [Table.orbit, Function.iterate_succ_apply, Table.advance, h, Sum.elim_inr, id_eq]

theorem closed_diverges_proof {t : Table K m} (c : Closed t) {s : State K} (h : c.marked s = true) :
    t.Diverges s := by
  intro n
  induction n generalizing s with
  | zero =>
    obtain ⟨v,hv,_⟩ := c.closed s h
    exact ⟨v,hv⟩
  | succ n ih =>
    obtain ⟨v,hv,hm⟩ := c.closed s h
    rw [orbit_shift_proof t hv n]
    exact ih hm

theorem orbit_classification_proof (t : Table K m) (s : State K) :
    (∃ n r, t.silentStep (t.orbit s n) = .inl r) ∨
      (t.Diverges s ∧ ∃ i j, i < j ∧ t.orbit s i = t.orbit s j) := by
  classical
  by_cases done : ∃ n r, t.silentStep (t.orbit s n) = .inl r
  · exact .inl done
  refine .inr ⟨?_, ?_⟩
  · intro n
    cases h : t.silentStep (t.orbit s n) with
    | inl r => exact (done ⟨n,r,h⟩).elim
    | inr v => exact ⟨v,rfl⟩
  · have h : ¬ Function.Injective (t.orbit s) := by
      intro inj
      let : Finite Nat := Finite.of_injective _ inj
      exact not_finite Nat
    obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.1 h
    by_cases lt : i < j
    · exact ⟨i,j,lt,eq⟩
    · exact ⟨j,i,by omega,eq.symm⟩

theorem all_divergent_closed_proof (t : Table K m) :
    ∃ c : Closed t, ∀ s, c.marked s = true ↔ t.Diverges s := by
  classical
  let marked (s : State K) := decide (t.Diverges s)
  have closed (s : State K) (h : marked s = true) :
      ∃ v, t.silentStep s = .inr v ∧ marked v = true := by
    have d : t.Diverges s := of_decide_eq_true h
    obtain ⟨v,hv⟩ := d 0
    refine ⟨v,hv,decide_eq_true ?_⟩
    intro n
    rw [← orbit_shift_proof t hv n]
    exact d (n+1)
  exact ⟨⟨marked,closed⟩,fun _ => Iff.of_eq decide_eq_true_eq⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
