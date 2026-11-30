module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Replay
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Nested.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat}

theorem entry_opcode (t : Table K m) (q : Bool) :
    t.residual.opcode (rootEntry t t.start q) = t.opcode t.start := by
  simp only [Table.residual, rootEntry, Table.atRow, rootTag, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl,
    Table.root, residualState_index, Table.program, Program.close, Plan.header]

theorem replay_of_prefix_proof {t : Table K m} {u : Table L m}
    (h : ∀ q, prefixObserve t.source q = prefixObserve u.source q) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) := by
  have a := WithPhaseUniformity.ofTablePacking false (outline_replay_proof t t.start)
  have b := WithPhaseUniformity.ofTablePacking false (outline_replay_proof u u.start)
  have ap := prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false a t.source_typed_proof.hasType
    (t.outlined_typed t.start).hasType)
  have bp := prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false b u.source_typed_proof.hasType
    (u.outlined_typed u.start).hasType)
  have residual := Nested.residual_prefix_replay ((entry_opcode t false).trans (entry_opcode t true).symm)
    ((entry_opcode u false).trans (entry_opcode u true).symm)
    (fun q => (ap q).symm.trans ((h q).trans (bp q)))
  exact a.trans (residual.trans b.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
