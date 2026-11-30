module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.TwoCopy.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.BinaryFibers.Replay

/-! # Replay surjective simulations with at most two rows per fiber -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N K P : Nat} {source : NTable N} {target : NTable K}
  {ρ : Fin (N + 1) → Fin (K + 1)}

/-- The original table is exactly the closed suffix of the constructed padding. -/
theorem padded_closedTail (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1)) :
    source.ClosedTail (paddedTable source target indices pick) :=
  closed_tail_proof indices pick

/-- No prefix row is graph-reachable from the padded entry. -/
theorem padded_prefix_unreachable (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1))
    (i : Fin (P + 1)) : ¬ (paddedTable source target indices pick).Reachable (frontIdx P i) :=
  prefix_unreachable_proof indices pick i

/-- The same padded table is a two-copy simulation of the written quotient. -/
theorem padded_twoCopy (sim : RowSimulation source target ρ) (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1))
    (rightInv : Function.RightInverse pick ρ) :
    (paddedTable source target indices pick).TwoCopy target (paddedMap ρ indices) :=
  padded_two_copy_proof sim two indices pick rightInv

/-- Add one unreachable row per singleton fiber, then use closed-tail
deletion and a simultaneous binary fold. Uniformly double fibers use
the two-copy fold directly. -/
theorem replay (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2) :
    WithGuardedTablePacking.Eqv false [Bit] source.source target.source [Bit] :=
  replay_proof sim onto two

theorem replay_withExit (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (source.withExit k) (target.withExit k) L :=
  .lsubstPost (replay sim onto two) source.source_typed target.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    Valid (source.withExit_typed hk).hasType (target.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (replay_withExit sim onto two hk) _ _

theorem same_ordered_traces (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    {L : LCtx (Ty Empty)} {k : Region signature.Instr} (hk : ValueBranches [Bit, Bit] k L) :
    observe (source.withExit k) = observe (target.withExit k) :=
  funext (observe_eq_of_valid (valid_withExit sim onto two hk))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers
