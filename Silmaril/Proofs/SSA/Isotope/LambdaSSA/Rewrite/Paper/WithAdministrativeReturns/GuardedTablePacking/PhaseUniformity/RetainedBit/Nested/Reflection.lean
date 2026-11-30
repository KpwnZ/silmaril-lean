module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Nested.Replay
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Nested.Transfer

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat}

private theorem to_cover (t : Table K m) :
    WithPhaseUniformity.Eqv false [Bit] t.source (cover t.residual (rootEntry t.start)).source (Bits m) :=
  (WithPhaseUniformity.ofTablePacking false (outline_replay_proof t t.start)).trans
    (cover_replay t.residual (rootEntry t.start) ((entry_opcode t t.start false).trans (entry_opcode t t.start true).symm)).symm

theorem replay_of_prefix_proof {t : Table K m} {u : Table L m}
    (h : ∀ q, prefixObserve t.source q = prefixObserve u.source q) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) := by
  have e := to_cover t
  have f := to_cover u
  have a := prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false e t.source_typed.hasType
    (cover t.residual (rootEntry t.start)).source_typed.hasType)
  have b := prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false f u.source_typed.hasType
    (cover u.residual (rootEntry u.start)).source_typed.hasType)
  exact e.trans ((RetainedBit.prefix_eq_iff_replay.1 (fun q => (a q).symm.trans ((h q).trans (b q)))).trans f.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
