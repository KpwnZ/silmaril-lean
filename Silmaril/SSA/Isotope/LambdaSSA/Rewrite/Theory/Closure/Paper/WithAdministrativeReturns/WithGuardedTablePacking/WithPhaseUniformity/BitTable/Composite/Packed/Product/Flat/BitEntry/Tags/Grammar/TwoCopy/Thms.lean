module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.TwoCopy.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.TwoCopy.Replay

/-! # Fold two copies of a finite positional table at once

A layout identifies the written state sum with two copies of the entire
target state sum. The dispatcher square is checked in default Paper.
The binary-fold rule applies to that larger payload, and guarded table
packing transfers the resulting equation to the literal endpoints.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.TwoCopy

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N K : Nat} {source : NTable N} {target : NTable K}
  {ρ : Fin (N + 1) → Fin (K + 1)}

/-- A certified two-copy simulation replays at the original entries. -/
theorem replay (cert : source.TwoCopy target ρ) :
    WithGuardedTablePacking.Eqv false [Bit] source.source target.source [Bit] :=
  replay_proof cert

/-- The same replay retains any common guarded ordered-exit continuation. -/
theorem replay_withExit (cert : source.TwoCopy target ρ) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (source.withExit k) (target.withExit k) L :=
  .lsubstPost cert.replay source.source_typed target.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (cert : source.TwoCopy target ρ) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    Valid (source.withExit_typed hk).hasType (target.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (cert.replay_withExit hk) _ _

/-- Equality in the original complete ordered trace evaluator. -/
theorem same_ordered_traces (cert : source.TwoCopy target ρ) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    observe (source.withExit k) = observe (target.withExit k) :=
  funext (observe_eq_of_valid (cert.valid_withExit hk))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.TwoCopy
