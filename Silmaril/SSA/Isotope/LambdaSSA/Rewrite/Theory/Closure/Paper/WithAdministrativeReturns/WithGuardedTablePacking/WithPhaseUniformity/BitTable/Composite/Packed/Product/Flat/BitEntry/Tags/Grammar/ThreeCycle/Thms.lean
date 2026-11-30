module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ThreeCycle.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.ThreeCycle.Replay

/-! # Literal three-cycle replay by structural tripling

The written positional dispatcher is a three-phase schedule of its
target round. Native block elimination batches the three rounds. The
existing Unit η equations suffice for tripling at the packed Bit state.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {three : NTable 2} {one : NTable 0} {order : Fin 3 ≃ Fin 3}

/-- Replay of a literal three-cycle in the guarded table-packing closure. -/
theorem replay (cert : three.CycleLift one order) :
    WithGuardedTablePacking.Eqv false [Bit] three.source one.source [Bit] :=
  replay_proof cert

theorem replay_withExit (cert : three.CycleLift one order) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (three.withExit k) (one.withExit k) L :=
  .lsubstPost cert.replay three.source_typed one.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (cert : three.CycleLift one order) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    Valid (three.withExit_typed hk).hasType (one.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (cert.replay_withExit hk) _ _

theorem same_ordered_traces (cert : three.CycleLift one order) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    observe (three.withExit k) = observe (one.withExit k) :=
  funext (observe_eq_of_valid (cert.valid_withExit hk))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.CycleLift
