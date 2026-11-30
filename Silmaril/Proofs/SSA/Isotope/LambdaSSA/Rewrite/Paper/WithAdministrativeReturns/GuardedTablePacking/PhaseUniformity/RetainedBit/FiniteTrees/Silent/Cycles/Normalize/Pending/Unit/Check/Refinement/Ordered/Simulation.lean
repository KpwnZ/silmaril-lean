module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Thms
public import Silmaril.Semantics.Elgot.Approximation.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered

open Silmaril.Elgot (Iterate iter LawfulElgotMonad)
open Silmaril.Elgot.OrderedKleisli
open Paper.WithCaseBind.BitQuery (queryBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {F : Type → Type} [Monad F] [LawfulMonad F]
  [∀ X : Type, Preorder (F X)] [∀ X : Type, OrderBot (F X)]
  (request : Bool → value Bit → F (value Answer))
  {N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)

private theorem spin_approx (n : Nat) : approx request g n (.jump 0) = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bottomApprox (body request g) (n+1) 0 = ⊥
    rw [bottomApprox_succ]
    change (pure (Sum.inr (0 : Fin (N+1))) >>= Sum.elim pure (bottomApprox (body request g) n)) = ⊥
    rw [pure_bind]
    exact ih

private theorem request_approx (i : Fin N) (n : Nat) :
    approx request g (n+1) (.jump i.succ) =
      (request (g.opcode i) (bit (g.query i)) >>= fun
        | .inl v => approx request g n (g.reply i false (queryBit v))
        | .inr v => approx request g n (g.reply i true (queryBit v))) := by
  change bottomApprox (body request g) (n+1) i.succ = _
  rw [bottomApprox_succ]
  change (planStepWith request (g.requestRow i) >>= Sum.elim pure (bottomApprox (body request g) n)) = _
  rw [UnitTable.requestRow, planStepWith, bind_assoc]
  apply bind_congr
  intro reply
  have unit (a : ResidualAction N m) : unitAction (ResidualAction.toTransfer a) = a := by cases a <;> rfl
  cases reply with
  | inl v => cases e : queryBit v <;> simp only [e, Bool.false_eq_true, ↓reduceIte, planStepWith, pure_bind,
      unit, approx, select]
  | inr v => cases e : queryBit v <;> simp only [e, Bool.false_eq_true, ↓reduceIte, planStepWith, pure_bind,
      unit, approx, select]

theorem simulation_approx_proof (mono : BindMonotone (m := F)) {R : Fin N → Fin M → Prop}
    (steps : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl))
    (n : Nat) {x : ResidualAction N m} {y : ResidualAction M m} (related : ActionRefines R x y) :
    approx request g n x ≤ approx request h n y := by
  induction n generalizing x y with
  | zero =>
    cases related with
    | spin => exact bot_le
    | exit => exact le_rfl
    | request => exact le_rfl
  | succ n ih =>
    cases related with
    | spin y => rw [spin_approx]; exact bot_le
    | exit => exact le_rfl
    | request i j rel =>
      obtain ⟨op,q,reply⟩ := steps i j rel
      rw [request_approx, request_approx, op, q]
      apply mono le_rfl
      rintro (v|v)
      · exact ih (reply false (queryBit v))
      · exact ih (reply true (queryBit v))

variable [Iterate F]

theorem simulation_limit_proof (mono : BindMonotone (m := F)) (least : BottomIteration (M := F))
    {R : Fin N → Fin M → Prop}
    (steps : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl))
    {x : ResidualAction N m} {y : ResidualAction M m} (related : ActionRefines R x y) :
    denote request g x ≤ denote request h y := by
  have finite n := simulation_approx_proof request g h mono steps n related
  have upper (n : Nat) : approx request h n y ≤ denote request h y := by
    cases y with
    | exit => exact le_rfl
    | jump j => exact (least (body request h) j).1 ⟨n,rfl⟩
  cases x with
  | exit e b => exact (finite 0).trans (upper 0)
  | jump i =>
    apply (least (body request g) i).2
    rintro _ ⟨n,rfl⟩
    exact (finite n).trans (upper n)

theorem spin_limit_le_bot_proof (least : BottomIteration (M := F)) :
    denote request g (.jump 0) ≤ ⊥ := by
  apply (least (body request g) 0).2
  rintro _ ⟨n,rfl⟩
  exact (spin_approx request g n).le

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered
