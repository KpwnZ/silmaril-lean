module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Nested.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Reflection
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Typing

/-! # Native outlining of finite request trees

The literal graph enumerates closed request subtrees at the finitely
many header and reply histories. Block elimination treats transfers
back to original headers as exits of the auxiliary block. Its
fixpoint equation expands each worker along proper subtrees, which
recovers the source body by structural induction.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K L m : Nat}

theorem Program.written_typed {n : Nat} (p : Program K m n) (history : History n)
    {Γ : VCtx (Ty Empty)} :
    ValueBranches (Bit :: Γ) (p.written history) (Bits (K+1) ++ Bits m) :=
  p.written_typed_proof history

theorem Table.enter_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  t.enter_typed_proof i

theorem Table.source_typed (t : Table K m) : ValueBranches [Bit] t.source (Bits m) :=
  t.source_typed_proof

/-- Native replay from the written tree CFG to the constant-query
Unit rows, with the unchanged ordered Bit exits. -/
theorem Table.outline_replay (t : Table K m) (i : Fin (K+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.outlined i) (Bits m) :=
  outline_replay_proof t i

theorem Table.prefix_outlined (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    prefixObserve (t.enter i) q = prefixObserve (t.outlined i) q :=
  prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false
    (WithPhaseUniformity.ofTablePacking false (t.outline_replay i)) (t.enter_typed i).hasType (t.outlined_typed i).hasType) q

variable {t : Table K m} {u : Table L m}

/-- The original prefix and ordered-return observations characterize
replay in the opt-in phase-uniformity theory, with no exit-access premise. -/
theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  ⟨replay_of_prefix_proof, fun replay => prefix_eq_of_valid
    (WithPhaseUniformity.valid_of_eqv false replay t.source_typed.hasType u.source_typed.hasType)⟩

/-- The validity statement uses the existing coherent shared-tensor
central-unit strong Elgot Freyd model class. -/
theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  ⟨fun eq => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 eq) _ _, prefix_eq_of_valid⟩

theorem replay_iff_valid :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  prefix_eq_iff_replay.symm.trans prefix_eq_iff_valid

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
