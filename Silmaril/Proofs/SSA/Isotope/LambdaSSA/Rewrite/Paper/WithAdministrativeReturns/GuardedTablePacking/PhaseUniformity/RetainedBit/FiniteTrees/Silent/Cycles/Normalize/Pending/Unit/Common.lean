module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop.Reflection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop
  (iter_induction mem_pure)

variable {N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)

theorem spin_empty_proof (rows : Fin (N+1) → Plan N m) (spin : rows 0 = spinPlan N m) :
    (action rows (.jump 0)).outcomes = ∅ := by
  change (iter (planStepWith request ∘ rows) 0).outcomes = ∅
  have step : (planStepWith request ∘ rows) 0 = pure (.inr 0) := by rw [Function.comp_apply, spin]; rfl
  apply Set.eq_empty_of_subset_empty
  have inv := iter_induction (planStepWith request ∘ rows) (fun i => if i = 0 then ∅ else Set.univ)
  have result := inv ?_ ?_ ?_ 0
  · simpa using result
  · intro i tag w hit
    by_cases hi : i = 0
    · subst i
      rw [step] at hit
      cases (mem_pure.1 hit).1
    · simp [hi]
  · intro i value w hit
    by_cases hi : i = 0
    · subst i
      rw [step] at hit
      cases Except.ok.inj (mem_pure.1 hit).1
    · simp [hi]
  · intro i j u r v hit later
    by_cases hi : i = 0
    · subst i
      rw [step] at hit
      have eq := Sum.inr.inj (Except.ok.inj (mem_pure.1 hit).1)
      subst j
      simp at later
    · simp [hi]

private def head (g : UnitTable N m) : ResidualAction N m → Option (Except RequestTag Result)
  | .exit e b => some (.ok (e.val, encodeBit (bit b)))
  | .jump j => Fin.cases none (fun i => some (.error (g.opcode i,g.query i))) j

private theorem head_spec {r : Except RequestTag Result} (a : ResidualAction N m) :
    (r, (1 : Word)) ∈ (action g.row a).outcomes ↔ head g a = some r := by
  cases a with
  | exit e b => simp [action_exit, head, eq_comm]
  | jump j =>
    induction j using Fin.cases with
    | zero => simp [spin_empty_proof g.row rfl, head]
    | succ i =>
      rw [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow, pending_at_empty]
      simp [head, eq_comm]

private theorem head_eq {a : ResidualAction N m} {b : ResidualAction M m}
    (same : action g.row a = action h.row b) : head g a = head h b := by
  have heads (r : Except RequestTag Result) : head g a = some r ↔ head h b = some r := by
    rw [← head_spec g a, ← head_spec h b, same]
  cases e : head g a with
  | none =>
    cases e' : head h b with
    | none => rfl
    | some r => cases e.symm.trans ((heads r).2 e')
  | some r => exact ((heads r).1 e).symm

def Matched (i : Fin N) (j : Fin M) : Prop :=
  action g.row (.jump i.succ) = action h.row (.jump j.succ)

private theorem bit_inj {b c : Bool} (eq : encodeBit (bit b) = encodeBit (bit c)) : b = c := by
  cases b <;> cases c <;> first | rfl | cases eq

theorem matching {a : ResidualAction N m} {b : ResidualAction M m}
    (same : action g.row a = action h.row b) : ActionMatch (Matched g h) a b := by
  have heads := head_eq g h same
  cases a with
  | exit e q =>
    cases b with
    | exit e' q' =>
      have returned := Prod.mk.inj (Except.ok.inj (Option.some.inj heads))
      rw [Fin.ext returned.1, bit_inj returned.2]
      exact .exit e' q'
    | jump j => induction j using Fin.cases <;> simp [head] at heads
  | jump i =>
    cases b with
    | exit e q => induction i using Fin.cases <;> simp [head] at heads
    | jump j =>
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact .spin
      · contradiction
      · contradiction
      · exact .request _ _ same

private theorem toTransfer_unit (a : ResidualAction N m) : unitAction (ResidualAction.toTransfer a) = a := by
  cases a <;> rfl

theorem step_match {i : Fin N} {j : Fin M} (same : Matched g h i j) :
    g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, action g.row (g.reply i tag pl) = action h.row (h.reply j tag pl) := by
  unfold Matched at same
  simp only [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow] at same
  obtain ⟨op,q,arms⟩ := (request_eq_iff_step _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 same
  refine ⟨op,q,fun tag pl => ?_⟩
  have sameArm := arms tag pl
  cases tag <;> cases pl <;>
    simpa [arm, plan_stop, toTransfer_unit] using sameArm

private inductive Reached (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) :
    Fin N → Fin M → Prop
  | seed (q : Bool) {i : Fin N} {j : Fin M} (left : a q = .jump i.succ) (right : b q = .jump j.succ) :
      Reached a b i j
  | next {i i' : Fin N} {j j' : Fin M} (previous : Reached a b i j) (tag pl : Bool)
      (left : g.reply i tag pl = .jump i'.succ) (right : h.reply j tag pl = .jump j'.succ) :
      Reached a b i' j'

private theorem related_at_jump {R : Fin N → Fin M → Prop} {a : ResidualAction N m}
    {b : ResidualAction M m} (related : ActionMatch R a b) (i : Fin N) (j : Fin M)
    (left : a = .jump i.succ) (right : b = .jump j.succ) : R i j := by
  cases related with
  | spin => exact (Fin.succ_ne_zero i (ResidualAction.jump.inj left).symm).elim
  | exit => cases left
  | request u v rel =>
    have hi := Fin.succ_inj.1 (ResidualAction.jump.inj left)
    have hj := Fin.succ_inj.1 (ResidualAction.jump.inj right)
    exact hi ▸ hj ▸ rel

private theorem reached_related {R : Fin N → Fin M → Prop}
    {a : Bool → ResidualAction N m} {b : Bool → ResidualAction M m}
    (roots : ∀ q, ActionMatch R (a q) (b q))
    (step : ∀ i j, R i j → ∀ tag pl, ActionMatch R (g.reply i tag pl) (h.reply j tag pl))
    {i : Fin N} {j : Fin M} (reached : Reached g h a b i j) : R i j := by
  induction reached with
  | seed q left right => exact related_at_jump (roots q) _ _ left right
  | next _ tag pl left right ih => exact related_at_jump (step _ _ ih tag pl) _ _ left right

private abbrev Pair (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) :=
  {p : Fin N × Fin M // Reached g h a b p.1 p.2}

private theorem zip {P : Nat} {R : Fin N → Fin M → Prop} {entry : Bool → ResidualAction N m} {entry' : Bool → ResidualAction M m}
    (index : Pair g h entry entry' ≃ Fin P)
    {a : ResidualAction N m} {b : ResidualAction M m} (related : ActionMatch R a b)
    (reach : ∀ i j, a = .jump i.succ → b = .jump j.succ → Reached g h entry entry' i j) :
    ∃ x : ResidualAction P m,
      x.map (withSpin (fun i => (index.symm i).val.1)) = a ∧
      x.map (withSpin (fun i => (index.symm i).val.2)) = b := by
  cases related with
  | spin => exact ⟨.jump 0,rfl,rfl⟩
  | exit e b => exact ⟨.exit e b,rfl,rfl⟩
  | request i j _ =>
    refine ⟨.jump (index ⟨(i,j),reach i j rfl rfl⟩).succ, ?_, ?_⟩ <;>
      simp [ResidualAction.map, withSpin, Function.comp_def]

theorem common_of_relation_proof {R : Fin N → Fin M → Prop}
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (roots : ∀ q, ActionMatch R (a q) (b q))
    (step : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionMatch R (g.reply i tag pl) (h.reply j tag pl)) :
    Nonempty (CommonUnit g h a b) := by
  classical
  let _ : Finite (Pair g h a b) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (Pair g h a b) := Fintype.ofFinite _
  let index := Fintype.equivFin (Pair g h a b)
  let atPair (p : Pair g h a b) := step _ _ (reached_related g h roots
    (fun i j rel => (step i j rel).2.2) p.property)
  let chooseReply (p : Pair g h a b) (tag pl : Bool) :=
    zip g h index ((atPair p).2.2 tag pl) (fun _ _ => .next p.property tag pl)
  let chooseEntry (q : Bool) :=
    zip g h index (roots q) (fun _ _ => .seed q)

  let table : UnitTable (Fintype.card (Pair g h a b)) m :=
    ⟨fun i => g.opcode (index.symm i).val.1, fun i => g.query (index.symm i).val.1,
      fun i tag pl => Classical.choose (chooseReply (index.symm i) tag pl)⟩
  refine ⟨⟨_,table,fun q => Classical.choose (chooseEntry q),
    fun i => (index.symm i).val.1, fun i => (index.symm i).val.2, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨fun _ => rfl, fun _ => rfl,
      fun i tag pl => (Classical.choose_spec (chooseReply (index.symm i) tag pl)).1⟩
  · exact ⟨fun i => (atPair (index.symm i)).1,
      fun i => (atPair (index.symm i)).2.1,
      fun i tag pl => (Classical.choose_spec (chooseReply (index.symm i) tag pl)).2⟩
  · exact fun q => (Classical.choose_spec (chooseEntry q)).1
  · exact fun q => (Classical.choose_spec (chooseEntry q)).2

theorem common_of_observe_proof (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (same : ∀ q, observe (g.enter a) q = observe (h.enter b) q) : Nonempty (CommonUnit g h a b) := by
  apply common_of_relation_proof g h (R := Matched g h) a b
  · intro q
    apply matching
    simpa only [UnitTable.enter, selected_observe] using same q
  · intro i j rel
    obtain ⟨op,q,next⟩ := step_match g h rel
    exact ⟨op,q,fun tag pl => matching g h (next tag pl)⟩

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)

theorem unit_request_outcomes_proof (g : UnitTable N m) (i : Fin N) (r : Except RequestTag TwoExitPoll.Result) (w : Word) :
    (r,w) ∈ (action g.row (.jump i.succ)).outcomes ↔
      (r = .error (g.opcode i,g.query i) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (action g.row (g.reply i tag pl)).outcomes ∧
        FreeMonoid.of (event (g.opcode i) (g.query i) (tag,pl)) * tail = w := by
  rw [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow, plan_ask_outcomes]
  have unit (x : ResidualAction N m) : unitAction (ResidualAction.toTransfer x) = x := by cases x <;> rfl
  have arm_eq (tag pl : Bool) : plan g.row (arm tag pl
      (.stop (ResidualAction.toTransfer (g.reply i false false)))
      (.stop (ResidualAction.toTransfer (g.reply i false true)))
      (.stop (ResidualAction.toTransfer (g.reply i true false)))
      (.stop (ResidualAction.toTransfer (g.reply i true true)))) =
      action g.row (g.reply i tag pl) := by
    cases tag <;> cases pl <;> simp only [arm, Bool.false_eq_true, ↓reduceIte, plan_stop, unit]
  simp only [arm_eq]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
