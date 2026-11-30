module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Example.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Reflection
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Execution

/-! # A state-changing cycle whose last reply observes an ordered position -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits.Example

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open NTable.OrderedReflection (prefixObserve)
open TwoExitPoll (Result)

private theorem more (slot : Fin 3) (i : Fin 3) (q pl : Bool) (r : Except Bool Result) (v : Word) :
    (r, FreeMonoid.of (event ((cycle slot).label i) q (false,pl)) * v) ∈ observations (cycle slot) i q ↔
      (r,v) ∈ observations (cycle slot) (next i) pl :=
  exchange_iff q false pl r v

set_option backward.isDefEq.respectTransparency false in
theorem run_word_proof (slot : Fin 3) (r : Except Bool Result) :
    (r, cycleWord) ∈ (prefixObserve (cycle slot).source false).outcomes ↔ r = .ok (returned slot true) := by
  rw [entry_observations_proof]
  change _ ∈ observations (cycle slot) 0 false ↔ _
  unfold cycleWord
  have e0 := more slot 0 false true r
  have e1 := more slot 1 true false r
  have e2 := more slot 2 false true r
  have e3 := more slot 0 true false r
  have e4 := more slot 1 false true r
  have label0 : (cycle slot).label 0 = false := rfl
  have label1 : (cycle slot).label 1 = true := rfl
  have label2 : (cycle slot).label 2 = false := rfl
  rw [label0] at e0 e3
  rw [label1] at e1 e4
  rw [label2] at e2
  rw [e0]
  change _ ∈ observations (cycle slot) 1 true ↔ _
  rw [e1]
  change _ ∈ observations (cycle slot) 2 false ↔ _
  rw [e2]
  change _ ∈ observations (cycle slot) 0 true ↔ _
  rw [e3]
  change _ ∈ observations (cycle slot) 1 false ↔ _
  rw [e4]
  change _ ∈ observations (cycle slot) 2 true ↔ _
  have finish := exchange_iff (s := cycle slot) (i := 2) true true true r 1
  rw [label2] at finish
  rw [finish]
  change (r, (1 : Word)) ∈ {((Except.ok (returned slot true) : Except Bool Result), (1 : Word))} ↔ _
  simp

theorem three_exits_proof (i : Fin 3) :
    ∃ w, (.ok (returned i true), w) ∈ (prefixObserve (cycle 2).source false).outcomes := by
  have exit_at (j : Fin 3) (q : Bool) :
      (.ok (returned j true), FreeMonoid.of (event ((cycle 2).label j) q (true,true)) * 1) ∈
        observations (cycle 2) j q := by
    apply (exchange_iff q true true _ 1).2
    have leg : (cycle 2).branch j true = .exit j := by fin_cases j <;> rfl
    rw [leg]
    exact Set.mem_singleton _
  rw [entry_observations_proof]
  fin_cases i
  · exact ⟨_, exit_at 0 false⟩
  · exact ⟨_, (more 2 0 false true (.ok (returned 1 true))
      (FreeMonoid.of (event true true (true,true)) * 1)).2 (exit_at 1 true)⟩
  · exact ⟨cycleWord, (entry_observations_proof (cycle 2) false) ▸ (run_word_proof 2 _).2 rfl⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits.Example
