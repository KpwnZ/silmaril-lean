module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.PhaseFold.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.PhaseFold.Replay

/-! # Merge two positional rows by a checked phase fold

Packing reads back the literal CFGs. The two row squares assemble into an
ordinary Paper dispatcher square. The existing binary-fold rule then
replays the entered loops in `WithGuardedTablePacking`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold

open Paper.WithCaseBind.BitQuery (signature)
open TwoExitPoll (observe observe_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {two : NTable 1} {one : NTable 0}

/-- Merge the rows at the original entries in the guarded table-packing quotient. -/
theorem replay (cert : two.PhaseFold one) :
    WithGuardedTablePacking.Eqv false [Bit] two.source one.source [Bit] :=
  replay_proof cert

/-- The same literal replay retains any common guarded ordered-exit continuation. -/
theorem replay_withExit (cert : two.PhaseFold one) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (two.withExit k) (one.withExit k) L :=
  .lsubstPost cert.replay two.source_typed one.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (cert : two.PhaseFold one) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    Valid (two.withExit_typed hk).hasType (one.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (cert.replay_withExit hk) _ _

/-- The original complete trace arrows retain their outward positions. -/
theorem same_ordered_traces (cert : two.PhaseFold one) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    observe (two.withExit k) = observe (one.withExit k) :=
  funext (observe_eq_of_valid (cert.valid_withExit hk))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.PhaseFold
