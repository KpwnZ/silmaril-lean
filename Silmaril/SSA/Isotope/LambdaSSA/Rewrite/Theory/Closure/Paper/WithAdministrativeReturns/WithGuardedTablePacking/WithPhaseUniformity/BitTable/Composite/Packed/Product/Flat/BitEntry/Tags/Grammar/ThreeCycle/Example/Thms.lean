module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ThreeCycle.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ThreeCycle.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.ThreeCycle.Example
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.ThreeCycle.Execution

/-! # The ternary cycle and its literal one-row quotient -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift.Example

open TwoExitPoll (observe)
open ClosedTail.Example (UnitExits exitRoute_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem certificate : original.CycleLift compact (Equiv.refl _) where
  start := rfl
  label _ := rfl
  branch i tag := by cases tag <;> rfl

theorem all_reachable (i : Fin 3) : original.Reachable i := reachable_proof i

/-- A surjective first merge would have to identify a pair, but traversing
the recursive arm then forces all three positions into that class. -/
theorem no_intermediate (l : Bool) (middle : NTable 1) (f : Fin 3 → Fin 2)
    (onto : Function.Surjective f) : ¬ RowSimulation (cycleN l) middle f :=
  fun sim => no_intermediate_proof l f onto sim.rowsAgree

theorem replay : WithGuardedTablePacking.Eqv false [Bit] before after UnitExits :=
  certificate.replay_withExit exitRoute_typed

theorem same_ordered_traces : observe before = observe after :=
  certificate.same_ordered_traces exitRoute_typed

theorem cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe before false).outcomes :=
  cycle_mem_proof out

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift.Example
