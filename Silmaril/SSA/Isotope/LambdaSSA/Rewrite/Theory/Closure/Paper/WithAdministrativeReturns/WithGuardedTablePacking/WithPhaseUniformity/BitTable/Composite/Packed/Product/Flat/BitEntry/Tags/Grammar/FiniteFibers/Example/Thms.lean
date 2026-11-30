module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.FiniteFibers.Example
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.FiniteFibers.Execution

/-! # A literal four-to-two quotient through six uniformly indexed rows -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers.Example

open BinaryFibers (Fiber)
open TwoExitPoll (observe observe_eq_of_valid)
open ClosedTail.Example (UnitExits exitRoute_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem simulation : RowSimulation original compact quotientRow := simulation_proof

theorem cardinalities :
    Fintype.card (Fiber quotientRow 0) = 3 ∧ Fintype.card (Fiber quotientRow 1) = 1 :=
  cardinalities_proof

theorem all_reachable (i : Fin 4) : original.Reachable i := reachable_proof i

theorem padded_suffix : original.ClosedTail (P := 1) padded :=
  padded_closedTail (fun _ => 1) representative

theorem padded_copies : padded.UniformCopies compact (paddedMap quotientRow (P := 1) (fun _ => 1)) 2 :=
  uniform_proof

theorem prefix_unreachable (i : Fin 2) : ¬ padded.Reachable (frontIdx 1 i) :=
  padded_prefix_unreachable (fun _ => 1) representative i

/-- The witnessed padding at common width three is used at both endpoints
of the intermediate replay. -/
theorem replay : WithPhaseUniformity.Eqv false [Bit] before after UnitExits :=
  .lsubstPost ((WithPhaseUniformity.ofTablePacking false padded_suffix.replay).symm.trans padded_copies.replay)
    original.source_typed compact.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ exitRoute_typed.hasType)

theorem valid : Valid (original.withExit_typed exitRoute_typed).hasType
    (compact.withExit_typed exitRoute_typed).hasType :=
  WithPhaseUniformity.valid_of_eqv false replay _ _

theorem same_ordered_traces : observe before = observe after :=
  funext (observe_eq_of_valid valid)

theorem cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe before false).outcomes :=
  cycle_mem_proof out

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers.Example
