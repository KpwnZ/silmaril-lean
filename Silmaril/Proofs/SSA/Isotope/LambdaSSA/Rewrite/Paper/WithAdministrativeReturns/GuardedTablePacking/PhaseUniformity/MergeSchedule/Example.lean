module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Thms
import Mathlib.Data.Fintype.Card

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.MergeSchedule.Example

theorem final_sim_proof : RowSimulation original compact finalMap where
  start := rfl
  label i := by fin_cases i <;> rfl
  branch i tag := by fin_cases i <;> cases tag <;> rfl

theorem early_blocked_proof (f : Fin 5 → Fin 4) (same : f 1 = f 2) (apart : f 3 ≠ f 4) :
    ¬ RowsAgree original f :=
  fun agree => apart (NLeaf.goto.inj (agree.branch 1 2 same false))

private theorem first_check : RowsAgree original (firstLayout.rowMap ∘ id) := by
  apply final_sim_proof.rowsAgree_of_dependencies
  · intro i j e
    exact congrArg secondLayout.rowMap e
  · intro i j tag p q e left right
    have indices : i = j ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
      fin_cases i <;> fin_cases j <;> revert e <;> decide
    have branches : original.branch i tag = original.branch j tag := by
      rcases indices with same | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [same]
      · rw [hi, hj]; cases tag <;> rfl
      · rw [hi, hj]; cases tag <;> rfl
    exact congrArg (firstLayout.rowMap ∘ id) (NLeaf.goto.inj (left.symm.trans (branches.trans right)))

def schedule_proof : MergeSchedule original 2 finalMap :=
  .merge (.merge .done firstLayout first_check) secondLayout final_sim_proof.rowsAgree

theorem reachable_proof (i : Fin 5) : original.Reachable i := by
  have r0 : original.Reachable 0 := .entry
  have r1 : original.Reachable 1 := .jump r0 (tag := false) rfl
  have r2 : original.Reachable 2 := .jump r0 (tag := true) rfl
  have r3 : original.Reachable 3 := .jump r1 (tag := false) rfl
  have r4 : original.Reachable 4 := .jump r2 (tag := false) rfl
  fin_cases i <;> assumption

theorem mutual_sim_proof : RowSimulation dependentCycle mutualTarget mutualMap where
  start := rfl
  label i := by fin_cases i <;> rfl
  branch i tag := by fin_cases i <;> cases tag <;> rfl

theorem mutual_reachable_proof (i : Fin 4) : dependentCycle.Reachable i := by
  have r0 : dependentCycle.Reachable 0 := .entry
  have r1 : dependentCycle.Reachable 1 := .jump r0 (tag := false) rfl
  have r2 : dependentCycle.Reachable 2 := .jump r1 (tag := false) rfl
  have r3 : dependentCycle.Reachable 3 := .jump r2 (tag := false) rfl
  fin_cases i <;> assumption

private theorem both_fibers (f : Fin 4 → Fin 3) (agree : RowsAgree dependentCycle f) :
    f 0 = f 2 ∧ f 1 = f 3 := by
  have first_or_second : f 0 = f 2 ∨ f 1 = f 3 := by
    by_contra! h
    have inj : Function.Injective f := by
      intro i j e
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (h.1 e).elim
        | exact (h.1 e.symm).elim
        | exact (h.2 e).elim
        | exact (h.2 e.symm).elim
        | have l := agree.label _ _ e; cases l
    have impossible : 4 ≤ 3 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
    omega
  rcases first_or_second with a | b
  · exact ⟨a, NLeaf.goto.inj (agree.branch 0 2 a false)⟩
  · exact ⟨(NLeaf.goto.inj (agree.branch 1 3 b false)).symm, b⟩

theorem mutual_no_first_proof (f : Fin 4 → Fin 3) (onto : Function.Surjective f) :
    ¬ RowsAgree dependentCycle f := by
  intro agree
  obtain ⟨a, b⟩ := both_fibers f agree
  let two : Fin 2 → Fin 3 := fun i => i.cases (f 0) fun _ => f 1
  have onto_two : Function.Surjective two := by
    intro j
    obtain ⟨i, rfl⟩ := onto j
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, a⟩
    · exact ⟨1, b⟩
  have impossible : 3 ≤ 2 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective two onto_two
  omega

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.MergeSchedule.Example
