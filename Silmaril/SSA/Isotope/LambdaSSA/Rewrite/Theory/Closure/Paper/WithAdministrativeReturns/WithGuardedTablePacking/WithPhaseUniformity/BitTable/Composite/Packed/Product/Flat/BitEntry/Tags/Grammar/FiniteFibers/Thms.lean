module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.FiniteFibers.Padding
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.FiniteFibers.Uniform

/-! # Replay all finite surjective simulations of literal Bit tables

The fixed phase fold for `n + 1` copies is `phaseFold A n`. Its square
uses the standard Paper step arrows and the chosen coproduct map that
keeps the exit and folds the state. Here `A` is the entire target state sum.

The replay uses the existing `WithPhaseUniformity` extension of
`WithGuardedTablePacking`. That extension includes the literal readback
and closed-tail deletion equations. Its soundness supplies the same
locally small coherent, shared-tensor, central-unit strong Elgot Freyd
validity used for the original ordered trace evaluator.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

open BinaryFibers (Fiber)
open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N K P n : Nat} {source : NTable N} {target : NTable K}
  {ρ : Fin (N + 1) → Fin (K + 1)}

/-- Replay with any checked uniform copy layout of the written rows. -/
theorem UniformCopies.replay (cert : source.UniformCopies target ρ n) :
    WithPhaseUniformity.Eqv false [Bit] source.source target.source [Bit] :=
  UniformCopies.replay_proof cert

namespace FiniteFibers

theorem padded_closedTail (classes : Fin (P + 1) → Fin (K + 1)) (pick : Fin (K + 1) → Fin (N + 1)) :
    source.ClosedTail (paddedTable source target classes pick) :=
  closed_tail_proof classes pick

theorem padded_prefix_unreachable (classes : Fin (P + 1) → Fin (K + 1)) (pick : Fin (K + 1) → Fin (N + 1))
    (i : Fin (P + 1)) : ¬ (paddedTable source target classes pick).Reachable (frontIdx P i) :=
  prefix_unreachable_proof classes pick i

/-- Pad each fiber to the stated common size. The resulting layout is a
coproduct of copies of the whole target, even with arbitrary copy routing. -/
theorem padded_uniform (sim : RowSimulation source target ρ)
    (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1)
    (indices : Fin (P + 1) ≃ Missing ρ n) (pick : Fin (K + 1) → Fin (N + 1))
    (rightInv : Function.RightInverse pick ρ) :
    (paddedTable source target (fun i => (indices i).1) pick).UniformCopies target
      (paddedMap ρ (fun i => (indices i).1)) n :=
  padded_uniform_proof sim bound indices pick rightInv

/-- Use a supplied finite upper bound for the common copy count. -/
theorem replay_of_bound (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1) :
    WithPhaseUniformity.Eqv false [Bit] source.source target.source [Bit] :=
  replay_bounded_proof sim onto bound

/-- Any finite surjective simulation replays between its literal endpoints.
The source row count supplies a common upper bound. -/
theorem replay (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ) :
    WithPhaseUniformity.Eqv false [Bit] source.source target.source [Bit] :=
  replay_proof sim onto

theorem replay_withExit (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    WithPhaseUniformity.Eqv false [Bit] (source.withExit k) (target.withExit k) L :=
  .lsubstPost (replay sim onto) source.source_typed target.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    Valid (source.withExit_typed hk).hasType (target.withExit_typed hk).hasType :=
  WithPhaseUniformity.valid_of_eqv false (replay_withExit sim onto hk) _ _

theorem same_ordered_traces (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    observe (source.withExit k) = observe (target.withExit k) :=
  funext (observe_eq_of_valid (valid_withExit sim onto hk))

end FiniteFibers
end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
