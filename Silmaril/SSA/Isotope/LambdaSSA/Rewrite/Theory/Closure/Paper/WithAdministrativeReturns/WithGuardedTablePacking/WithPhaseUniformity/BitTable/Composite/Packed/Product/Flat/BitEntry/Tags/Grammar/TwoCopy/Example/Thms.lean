module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.TwoCopy.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Example.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Thms
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The mutually dependent fibers of the four-row cycle fold together -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.TwoCopy.Example

open MergeSchedule.Example (dependentCycle mutualTarget mutualMap mutual_sim)
open ClosedTail.Example (UnitExits exitRoute exitRoute_typed cycleWord)
open TwoExitPoll (observe)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

/-- Rows 0 and 1 form one copy. Rows 2 and 3 form the other.
The fold sends 0 and 2 to row 0, and 1 and 3 to row 1. -/
theorem certificate : dependentCycle.TwoCopy mutualTarget mutualMap := by
  refine ⟨mutual_sim, (finSumFinEquiv (m := 2) (n := 2)).symm, ?_⟩
  intro i
  fin_cases i <;> rfl

theorem mutual_replay :
    WithGuardedTablePacking.Eqv false [Bit]
      (dependentCycle.withExit exitRoute) (mutualTarget.withExit exitRoute) UnitExits :=
  certificate.replay_withExit exitRoute_typed

theorem mutual_valid :
    Valid (dependentCycle.withExit_typed exitRoute_typed).hasType
      (mutualTarget.withExit_typed exitRoute_typed).hasType :=
  certificate.valid_withExit exitRoute_typed

theorem mutual_ordered_traces :
    observe (dependentCycle.withExit exitRoute) = observe (mutualTarget.withExit exitRoute) :=
  certificate.same_ordered_traces exitRoute_typed

/-- The representative complete run takes two state-changing feedback
edges before selecting either of the ordered Unit exits. -/
theorem mutual_cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈
      (observe (dependentCycle.withExit exitRoute) false).outcomes := by
  rw [mutual_ordered_traces]
  exact ClosedTail.Example.cycle_mem out

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.TwoCopy.Example
