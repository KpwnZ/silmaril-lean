module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.MergeSchedule.Example
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.MergeSchedule.Execution

/-! # Two literal merges, and a valid partition with no first merge -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.MergeSchedule.Example

open TwoExitPoll (observe)
open ClosedTail.Example (UnitExits exitRoute_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem final_sim : RowSimulation original compact finalMap := final_sim_proof

/-- Merging rows 1 and 2 requires identifying the two later destinations. -/
theorem early_blocked (f : Fin 5 → Fin 4) (same : f 1 = f 2) (apart : f 3 ≠ f 4) :
    ¬ RowsAgree original f :=
  early_blocked_proof f same apart

def schedule : MergeSchedule original 2 finalMap := schedule_proof

theorem all_reachable (i : Fin 5) : original.Reachable i := reachable_proof i

theorem replay : WithGuardedTablePacking.Eqv false [Bit] before after UnitExits :=
  schedule.replay_withExit final_sim exitRoute_typed

theorem same_ordered_traces : observe before = observe after :=
  schedule.same_ordered_traces final_sim exitRoute_typed

theorem cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe before false).outcomes :=
  cycle_mem_proof out

/-- The simultaneous partition is a valid row simulation at the entry. -/
theorem mutual_sim : RowSimulation dependentCycle mutualTarget mutualMap := mutual_sim_proof

theorem mutual_onto : Function.Surjective mutualMap := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem mutual_all_reachable (i : Fin 4) : dependentCycle.Reachable i :=
  mutual_reachable_proof i

/-- Every first pair merge would induce a surjective row map to three
rows. Agreement instead forces both fibers to collapse. -/
theorem mutual_no_first (f : Fin 4 → Fin 3) (onto : Function.Surjective f) :
    ¬ RowsAgree dependentCycle f :=
  mutual_no_first_proof f onto

/-- The final simulation cannot be factored into checked pair merges. -/
theorem mutual_no_schedule : ¬ Nonempty (MergeSchedule dependentCycle 1 mutualMap) := by
  rintro ⟨schedule⟩
  obtain ⟨ρ, onto, agree⟩ := schedule.first_merge (by decide)
  exact mutual_no_first ρ onto agree

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.MergeSchedule.Example
