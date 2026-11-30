module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.ClosedTail.Example

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail.Example

open Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem closed : small.ClosedTail (P := 0) large := closed_proof

theorem first_unreachable : ¬ large.Reachable 0 := by
  intro reachable
  obtain ⟨i, _, same⟩ := closed.reachable_iff.1 reachable
  exact Fin.succ_ne_zero i same

theorem replay : WithGuardedTablePacking.Eqv false [Bit] original pruned UnitExits :=
  closed.replay_withExit exitRoute_typed

theorem valid : Valid (large.withExit_typed exitRoute_typed).hasType
    (small.withExit_typed exitRoute_typed).hasType :=
  closed.valid_withExit exitRoute_typed

theorem same_ordered_traces : observe original = observe pruned :=
  funext (observe_eq_of_valid valid)

theorem cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe pruned false).outcomes :=
  cycle_mem_proof out

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail.Example
