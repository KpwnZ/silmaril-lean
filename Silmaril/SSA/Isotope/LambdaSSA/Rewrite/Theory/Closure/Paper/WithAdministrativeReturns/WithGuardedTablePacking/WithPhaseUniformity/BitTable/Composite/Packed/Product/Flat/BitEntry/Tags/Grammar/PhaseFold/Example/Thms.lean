module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.PhaseFold.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.PhaseFold.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.PhaseFold.Example

/-! # Replay of a state-changing alternating loop into one positional row -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold.Example

open TwoExitPoll (observe)
open ClosedTail.Example (UnitExits exitRoute_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem fold : two.PhaseFold one := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i tag
  cases tag <;> rfl

theorem second_reachable : two.Reachable 1 :=
  .jump .entry (tag := false) rfl

theorem replay : WithGuardedTablePacking.Eqv false [Bit] alternating folded UnitExits :=
  fold.replay_withExit exitRoute_typed

theorem same_ordered_traces : observe alternating = observe folded :=
  fold.same_ordered_traces exitRoute_typed

theorem cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe alternating false).outcomes :=
  cycle_mem_proof out

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold.Example
