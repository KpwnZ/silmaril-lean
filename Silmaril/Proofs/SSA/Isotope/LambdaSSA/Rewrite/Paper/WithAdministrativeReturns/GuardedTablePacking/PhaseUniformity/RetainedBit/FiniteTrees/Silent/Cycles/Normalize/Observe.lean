module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop.Reflection
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Reflection
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open Silmaril.Elgot (iter Iterate LawfulElgotMonad liftPure)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (Trace queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open NTable.OrderedReflection (prefixObserve observeWith rawWith)
open TwoExitPoll (Atoms Result failure encodeBit encodeAnswer)
open BitLoop.Prefix (prefixRequest)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop
  (iter_induction mem_pure)
open RetainedBit (RuntimeEnv RuntimeState inputEnv at_input_with at_request_with)

variable {N m : Nat}
section

variable {M : Type → Type _} [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (request : Bool → value Bit → M (value Answer))
  (raw : Primitive M Instr (Sigma Atoms))
  (badTerm : M (Value (Sigma Atoms))) (badRegion : M Result)

local notation "eval" => Semantics.Erasure.region badTerm badRegion raw
local notation "route" => Semantics.Interaction.splitTransfer
private def unitState (j : Fin (N+1)) : RuntimeState (N+1) := (j,.unit)

omit [LawfulElgotMonad M] in
private theorem run_action (env : RuntimeEnv) (a : ResidualAction N m) :
    (eval env a.render >>= pure ∘ route (N+1)) = pure (Sum.map id unitState (actionResult a)) := by
  cases a with
  | exit e b =>
    cases b <;> simp [ResidualAction.render, actionResult, Semantics.Erasure.region, Semantics.Erasure.term,
      literal, Paper.WithCaseBind.BitQuery.constructorBit, Semantics.Interaction.splitTransfer, encodeBit, bit,
      Semantics.encodeValue, show ∀ e : Nat, ¬ N+1+e < N+1 by omega]
  | jump j =>
    simp [ResidualAction.render, actionResult, Semantics.Erasure.region, Semantics.Erasure.term,
      Semantics.Interaction.splitTransfer, j.isLt, unitState]

omit [LawfulElgotMonad M] in
private theorem run_plan
    (compat : ∀ op q, raw (.ask op) (encodeBit (bit q)) = request op (bit q) >>= pure ∘ encodeAnswer)
    (p : Plan N m) (env : RuntimeEnv) :
    (eval env (unitBlock p) >>= pure ∘ route (N+1)) =
      planStepWith request p >>= pure ∘ Sum.map id unitState := by
  induction p generalizing env with
  | stop a => simpa only [unitBlock, planStepWith, pure_bind, Function.comp_apply] using run_action raw badTerm badRegion env (unitAction a)
  | ask op q a b c d ha hb hc hd =>
    let plans (tag pl : Bool) := if tag then (if pl then d else c) else if pl then b else a
    have written : unitBlock (.ask op q a b c d) = .case (.op (.ask op) (literal q))
        (.case (.var 0) (unitBlock (plans false false)) (unitBlock (plans false true)))
        (.case (.var 0) (unitBlock (plans true false)) (unitBlock (plans true true))) := rfl
    rw [written, at_request_with raw badTerm badRegion env op q (fun tag pl => unitBlock (plans tag pl))
      (request op (bit q)) (compat op q), planStepWith, bind_assoc, bind_assoc]
    apply bind_congr
    intro reply
    cases reply with
    | inl p =>
      cases h : queryBit p <;> simp only [h, Bool.false_eq_true, ↓reduceIte, plans, ha, hb]
    | inr p =>
      cases h : queryBit p <;> simp only [h, Bool.false_eq_true, ↓reduceIte, plans, hc, hd]

private noncomputable def evalStep (rows : Fin (N+1) → Plan N m)
    (env : RuntimeEnv) (s : RuntimeState (N+1)) : M (Result ⊕ RuntimeState (N+1)) :=
  eval (extend env s.2) (unitBlock (rows s.1)) >>= pure ∘ route (N+1)

theorem selected_eval_with
    (compat : ∀ op q, raw (.ask op) (encodeBit (bit q)) = request op (bit q) >>= pure ∘ encodeAnswer)
    (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (b : Bool) :
    eval (extend (fun _ => .unit) (encodeBit (bit b))) (selectedUnitCFG rows a) =
      Sum.elim pure (iter (planStepWith request ∘ rows)) (actionResult (a b)) := by
  change eval (inputEnv b) (selectedUnitCFG rows a) = _
  unfold selectedUnitCFG selectedEntry
  rw [Semantics.Erasure.region, inputEnv, at_input_with raw badTerm badRegion (fun _ => .unit) b]
  have branch : (if b then (a true).render else (a false).render) = (a b).render := by cases b <;> rfl
  rw [branch]
  let step := evalStep raw badTerm badRegion rows (inputEnv b)
  change eval (extend (inputEnv b) .unit) (a b).render >>=
      (Sum.elim pure (iter step) ∘ route (N+1)) = _
  have factoring :
      eval (extend (inputEnv b) .unit) (a b).render >>= (Sum.elim pure (iter step) ∘ route (N+1)) =
      (eval (extend (inputEnv b) .unit) (a b).render >>= pure ∘ route (N+1)) >>=
        Sum.elim pure (iter step) := by
    rw [bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    rfl
  rw [factoring, run_action, pure_bind]
  cases he : actionResult (a b) with
  | inl r => rfl
  | inr i =>
    let f := planStepWith request ∘ rows
    have square : (f >=> liftPure (Sum.map id unitState)) = (liftPure unitState >=> step) := by
      funext j
      simpa [liftPure, Bind.kleisliRight, step, f, evalStep, unitState]
        using (run_plan request raw badTerm badRegion compat (rows j) (extend (inputEnv b) .unit)).symm
    change iter step (unitState i) = iter f i
    simpa [liftPure, Bind.kleisliRight] using (congrFun (LawfulElgotMonad.uniformity f step unitState square) i).symm

end

private theorem planStep_prefix : (planStepWith prefixRequest : Plan N m → _) = planStep := by
  funext p
  induction p with
  | stop a => rfl
  | ask op q a b c d ha hb hc hd => simp only [planStepWith, planStep, ha, hb, hc, hd]

theorem selected_unit_prefix_proof (rows : Fin (N+1) → Plan N m)
    (a : Bool → ResidualAction N m) (b : Bool) :
    prefixObserve (selectedUnitCFG rows a) b = actionPrefix rows (a b) := by
  have same := selected_eval_with prefixRequest (rawWith true) failure failure
    (by intro op q; cases q <;> rfl) rows a b
  rw [planStep_prefix] at same
  exact same

theorem action_exit_empty_proof (rows : Fin (N+1) → Plan N m) (e : Fin m) (b : Bool) (r : Except Bool Result) :
    (r, (1 : Word)) ∈ (actionPrefix rows (.exit e b)).outcomes ↔
      r = .ok (e.val, encodeBit (bit b)) := by
  simp [actionPrefix, actionResult, Tagged.outcomes, Finite.outcomes_pure]

theorem plan_stop_prefix_proof (rows : Fin (N+1) → Plan N m) (a : Transfer N m) :
    planPrefix rows (.stop a) = actionPrefix rows (unitAction a) := by
  rw [planPrefix, planStep, pure_bind]
  rfl

theorem plan_request_prefix_proof (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m) :
    planPrefix rows (.ask op q a b c d) = prefixRequest op (bit q) >>= fun
      | .inl v => planPrefix rows (if queryBit v then b else a)
      | .inr v => planPrefix rows (if queryBit v then d else c) := by
  rw [planPrefix, planStep, bind_assoc]
  apply bind_congr
  intro r
  cases r with
  | inl v => cases e : queryBit v <;> simp [planPrefix, e]
  | inr v => cases e : queryBit v <;> simp [planPrefix, e]

theorem action_jump_prefix_proof (rows : Fin (N+1) → Plan N m) (i : Fin (N+1)) :
    actionPrefix rows (.jump i) = planPrefix rows (rows i) :=
  congrFun (LawfulElgotMonad.fixpoint (planStep ∘ rows)) i

private def replyPlan (tag pl : Bool) (a b c d : Plan N m) : Plan N m :=
  if tag then (if pl then d else c) else if pl then b else a

theorem request_outcomes_proof (rows : Fin (N+1) → Plan N m)
    (op q : Bool) (a b c d : Plan N m) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ (planPrefix rows (.ask op q a b c d)).outcomes ↔
      (r = .error op ∧ w = 1) ∨ ∃ tag pl v,
        (r,v) ∈ (planPrefix rows (if tag then (if pl then d else c) else if pl then b else a)).outcomes ∧
        FreeMonoid.of (event op q (tag,pl)) * v = w := by
  rw [plan_request_prefix_proof, pending_or_bind, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  apply or_congr_right
  have reply (tag pl : Bool) :
      (match answer tag pl with
      | .inl v => planPrefix rows (if queryBit v then b else a)
      | .inr v => planPrefix rows (if queryBit v then d else c)) =
      planPrefix rows (replyPlan tag pl a b c d) := by
    cases tag <;> cases pl <;> rfl
  constructor
  · rintro ⟨⟨tag,pl⟩, v, h, e⟩
    rw [reply] at h
    exact ⟨tag,pl,v,h,e⟩
  · rintro ⟨tag,pl,v,h,e⟩
    exact ⟨(tag,pl),v,by rw [reply]; exact h,e⟩

theorem request_reply_proof (rows : Fin (N+1) → Plan N m)
    (op q : Bool) (a b c d : Plan N m) (tag pl : Bool) (r : Except Bool Result) (w : Word) :
    (r, FreeMonoid.of (event op q (tag,pl)) * w) ∈ (planPrefix rows (.ask op q a b c d)).outcomes ↔
      (r,w) ∈ (planPrefix rows (if tag then (if pl then d else c) else if pl then b else a)).outcomes := by
  rw [request_outcomes_proof]
  constructor
  · rintro (⟨_,eq⟩ | ⟨tag',pl',v,h,eq⟩)
    · exact (one_ne_exchange eq.symm).elim
    · have head := List.cons.inj (congrArg FreeMonoid.toList eq)
      have same : tag' = tag ∧ pl' = pl := by simpa [event] using head.1
      have tail : v = w := by simpa using congrArg FreeMonoid.ofList head.2
      rcases same with ⟨rfl,rfl⟩
      subst v
      exact h
  · intro h
    exact .inr ⟨tag,pl,w,h,rfl⟩


theorem plan_request_empty_proof (rows : Fin (N+1) → Plan N m)
    (op q : Bool) (a b c d : Plan N m) (r : Except Bool Result) :
    (r, (1 : Word)) ∈ (planPrefix rows (.ask op q a b c d)).outcomes ↔ r = .error op := by
  rw [plan_request_prefix_proof, pending_or_bind, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  constructor
  · rintro (⟨eq,_⟩ | ⟨⟨tag,pl⟩, w, _, hw⟩)
    · exact eq
    · exact (one_ne_exchange hw.symm).elim
  · intro eq
    exact Or.inl ⟨eq,rfl⟩

theorem action_spin_empty_proof (rows : Fin (N+1) → Plan N m) (h : rows 0 = spinPlan N m) :
    (actionPrefix rows (.jump 0)).outcomes = ∅ := by
  change (iter (planStep ∘ rows) 0).outcomes = ∅
  have step : (planStep ∘ rows) 0 = pure (.inr 0) := by rw [Function.comp_apply, h]; rfl
  apply Set.eq_empty_of_subset_empty
  have inductionStep := iter_induction (planStep ∘ rows) (fun i => if i = 0 then ∅ else Set.univ)
  have subset := inductionStep ?_ ?_ ?_ 0
  · simpa using subset
  · intro i l w hl
    by_cases hi : i = 0
    · subst i
      rw [step] at hl
      cases (mem_pure.1 hl).1
    · simp [hi]
  · intro i r w hr
    by_cases hi : i = 0
    · subst i
      rw [step] at hr
      cases Except.ok.inj (mem_pure.1 hr).1
    · simp [hi]
  · intro i j u r v hj later
    by_cases hi : i = 0
    · subst i
      rw [step] at hj
      have eq := Sum.inr.inj (Except.ok.inj (mem_pure.1 hj).1)
      subst j
      simp at later
    · simp [hi]

theorem query_eq_of_visible_reply_proof {M : Nat} (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    {op q op' q' : Bool} {a b c d : Plan N m} {a' b' c' d' : Plan M m}
    (same : planPrefix rows (.ask op q a b c d) = planPrefix other (.ask op' q' a' b' c' d'))
    (tag pl : Bool) (r : Except Bool Result) (w : Word)
    (seen : (r,w) ∈ (planPrefix rows (if tag then (if pl then d else c) else if pl then b else a)).outcomes) :
    q = q' := by
  have exchange := (request_reply_proof rows op q a b c d tag pl r w).2 seen
  rw [same, request_outcomes_proof] at exchange
  rcases exchange with ⟨_,eq⟩ | ⟨tag',pl',v,_,eq⟩
  · exact (one_ne_exchange eq.symm).elim
  · have head := (List.cons.inj (congrArg FreeMonoid.toList eq)).1
    have fields : op' = op ∧ q' = q ∧ tag' = tag ∧ pl' = pl := by simpa [event] using head
    exact fields.2.1.symm

/-- An exchange appears in the original prefix observation only if
its continuation contributes an outcome. In particular the query of
a request whose every reply spins is absent from the observation. -/
theorem request_before_spin_proof (rows : Fin (N+1) → Plan N m) (spin : rows 0 = spinPlan N m)
    (op q : Bool) :
    (planPrefix rows (.ask op q (spinPlan N m) (spinPlan N m) (spinPlan N m) (spinPlan N m))).outcomes =
      {(.error op, (1 : Word))} := by
  ext ⟨r,w⟩
  rw [request_outcomes_proof]
  have empty : (planPrefix rows (spinPlan N m)).outcomes = ∅ := by
    rw [spinPlan, plan_stop_prefix_proof]
    exact action_spin_empty_proof rows spin
  simp only [ite_self, empty, Set.mem_empty_iff_false, false_and, exists_false, or_false,
    Set.mem_singleton_iff, Prod.mk.injEq]


end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
