module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.ClosedTail.Replay

/-! # Delete a prefix that the entry and retained rows bypass

The existing table-packing equation reads back both literal tables.
Constructor inclusion of the suffix gives a guarded simulation in
default Paper between the packed router loops. Thus the literal equation
is in WithGuardedTablePacking, with no phase-uniformity rule.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail

open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K P : Nat} {small : NTable K} {large : NTable (K + (P + 1))}

/-- The graph-reachable rows are exactly the image of the reachable
retained rows. No reply from a retained row can enter the prefix. -/
theorem reachable_iff (cert : small.ClosedTail large) {i : Fin (K + (P + 1) + 1)} :
    large.Reachable i ↔ ∃ j, small.Reachable j ∧ tailIdx P j = i :=
  reachable_proof cert

/-- Delete the prefix at the original entry. -/
theorem replay (cert : small.ClosedTail large) :
    WithGuardedTablePacking.Eqv false [Bit] large.source small.source [Bit] :=
  replay_proof cert

/-- Delete the same prefix while retaining an arbitrary common ordered
outward continuation on the literal CFGs. -/
theorem replay_withExit (cert : small.ClosedTail large) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    WithGuardedTablePacking.Eqv false [Bit] (large.withExit k) (small.withExit k) L :=
  .lsubstPost cert.replay large.source_typed small.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk.hasType)

theorem valid_withExit (cert : small.ClosedTail large) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) :
    Valid (large.withExit_typed hk).hasType (small.withExit_typed hk).hasType :=
  WithGuardedTablePacking.valid_of_eqv false (cert.replay_withExit hk) _ _

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail
