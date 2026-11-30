module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.SelectiveFold.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.SelectiveFold.Replay

/-! # Replay of an elementary pair merge at literal positional CFGs -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.SelectiveFold

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K : Nat} {large : NTable (K + 2)} {small : NTable (K + 1)}
  {ρ : Fin (K + 3) → Fin (K + 2)}

/-- A checked pair merge between the original tables, in
`WithGuardedTablePacking`. Only the two merged rows must share an
opcode. The remaining rows may have their own feedback. -/
theorem replay (cert : large.SelectiveFold small ρ) :
    WithGuardedTablePacking.Eqv false [Bit] large.source small.source [Bit] :=
  replay_proof cert

/-- Replay with any common guarded continuation at the original ordered exits. -/
theorem replay_withExit (cert : large.SelectiveFold small ρ) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (large.withExit k) (small.withExit k) L :=
  .lsubstPost cert.replay large.source_typed small.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (cert : large.SelectiveFold small ρ) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    Valid (large.withExit_typed hk).hasType (small.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (cert.replay_withExit hk) _ _

/-- Equality in the original complete trace evaluator at every input. -/
theorem same_ordered_traces (cert : large.SelectiveFold small ρ) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    observe (large.withExit k) = observe (small.withExit k) :=
  funext (observe_eq_of_valid (cert.valid_withExit hk))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.SelectiveFold
