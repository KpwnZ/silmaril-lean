module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.BinaryFibers.Example
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.BinaryFibers.Execution

/-! # One unreachable prefix row completes a cyclic two-copy fold -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example

open TwoExitPoll (observe)
open ClosedTail.Example (UnitExits exitRoute_typed)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem simulation : RowSimulation original compact quotientRow := simulation_proof

theorem cardinalities :
    Fintype.card (Fiber quotientRow 0) = 1 ∧
      Fintype.card (Fiber quotientRow 1) = 2 ∧ Fintype.card (Fiber quotientRow 2) = 2 :=
  cardinalities_proof

theorem all_reachable (i : Fin 5) : original.Reachable i := reachable_proof i

theorem pair_dependencies {Q : Nat} (f : Fin 5 → Fin (Q + 1)) (agree : RowsAgree original f) :
    (f 1 = f 2 → f 3 = f 4) ∧ (f 3 = f 4 → f 1 = f 2) :=
  depend_proof f agree

def singletonIndex : Fin 1 ≃ Singletons quotientRow := singletonIndex_proof

def padded : NTable 5 := paddedTable original compact singletonIndex representative

theorem padded_suffix : original.ClosedTail (P := 0) padded :=
  padded_closedTail singletonIndex representative

theorem padded_copies : padded.TwoCopy compact (paddedMap quotientRow singletonIndex) :=
  padded_twoCopy simulation bound_proof singletonIndex representative right_inverse_proof

theorem prefix_unreachable : ¬ padded.Reachable 0 :=
  padded_prefix_unreachable singletonIndex representative 0

theorem padded_start : padded.start = 1 :=
  padded_suffix.start

theorem prefix_jump : padded.branch 0 false = .goto 2 :=
  prefix_jump_proof

theorem replay : WithGuardedTablePacking.Eqv false [Bit] before after UnitExits :=
  (padded_suffix.replay_withExit exitRoute_typed).symm.trans (padded_copies.replay_withExit exitRoute_typed)

theorem same_ordered_traces : observe before = observe after :=
  BinaryFibers.same_ordered_traces simulation right_inverse_proof.surjective bound_proof exitRoute_typed

theorem cycle_mem (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe before false).outcomes :=
  cycle_mem_proof out

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example
