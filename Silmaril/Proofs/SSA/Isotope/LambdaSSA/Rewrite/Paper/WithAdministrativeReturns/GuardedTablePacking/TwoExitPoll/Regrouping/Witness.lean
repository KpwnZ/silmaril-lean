module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Regrouping.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DelimitedTree.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Unrolling.Positional.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Regrouping

open Silmaril.Elgot (iter)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.BoundSimulation (thenLocal localFeedback_typed)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

theorem exitsRow_typed_proof (Γ : VCtx (Ty Empty)) :
    ValueBranches (Bit :: Γ) exitsRow Labels :=
  .case (.op (.var (i := 0) rfl))
    (.br (ℓ := 1) rfl (.var (i := 0) rfl)) (.br (ℓ := 2) rfl (.var (i := 0) rfl))

theorem oneRow_typed_proof (Γ : VCtx (Ty Empty)) :
    ValueBranches (Bit :: Γ) oneRow Labels :=
  .case (.op (.var (i := 0) rfl)) (.br (ℓ := 0) rfl (.var (i := 0) rfl))
    (exitsRow_typed_proof (Bit :: Γ))

theorem twoRow_typed_proof (Γ : VCtx (Ty Empty)) :
    ValueBranches (Bit :: Γ) twoRow Labels :=
  .case (.op (.var (i := 0) rfl)) (oneRow_typed_proof (Bit :: Γ)) (exitsRow_typed_proof (Bit :: Γ))

theorem replay_fold_proof : Paper.WithCaseReturns.BinaryFold.Eqv false [Bit] two one Exits := by
  have native := Paper.WithCaseReturns.BinaryFold.regroup_feedback false (oneRow_typed_proof [])
  exact native

private theorem repeat_step :
    ((.inr true : Except Bool Result ⊕ Bool), repeatWord) ∈
      (Silmaril.Elgot.ExceptT.body oneTree.run false).outcomes :=
  (oneTree.step_mem _ _ _).2 ⟨0, true, rfl, rfl⟩

theorem different_steps_proof :
    Silmaril.Elgot.ExceptT.body oneTree.run false ≠ Silmaril.Elgot.ExceptT.body twoTree.run false := by
  intro h
  have mem : ((.inr true : Except Bool Result ⊕ Bool), repeatWord) ∈
      (Silmaril.Elgot.ExceptT.body twoTree.run false).outcomes :=
    h ▸ repeat_step
  obtain ⟨out, x, path, _⟩ := (twoTree.step_mem _ _ _).1 mem
  cases path

theorem afterRepeat_mem_proof (right : Bool) :
    (.ok ((if right then 1 else 0), encodeBit (bit false)), afterRepeat right) ∈
      (observe one false).outcomes := by
  rw [show observe one false = iter oneTree.run false from oneTree.observe_feedback false]
  apply (Tagged.mem_iter _ _ _ _).2
  cases right
  · exact .more repeat_step (.done ((oneTree.step_mem _ _ _).2 ⟨1, false, rfl, rfl⟩))
  · exact .more repeat_step (.done ((oneTree.step_mem _ _ _).2 ⟨2, false, rfl, rfl⟩))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.Regrouping
