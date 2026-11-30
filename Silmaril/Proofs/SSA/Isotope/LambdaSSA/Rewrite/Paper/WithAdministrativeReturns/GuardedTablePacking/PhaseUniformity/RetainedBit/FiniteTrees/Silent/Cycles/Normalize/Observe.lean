module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop.Reflection
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Reflection
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open Silmaril.Elgot (iter LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (Trace queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open NTable.OrderedReflection (prefixObserve observeWith rawWith)
open TwoExitPoll (Result failure encodeBit)
open BitLoop.Prefix (prefixRequest)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop
  (iter_induction mem_pure)
open RetainedBit (RuntimeEnv RuntimeState runtimeStep inputEnv at_input at_request iter_runtime)

variable {N m : Nat}
local notation "eval" => Semantics.Erasure.region failure failure (rawWith true)
local notation "route" => Semantics.Interaction.splitTransfer
private def unitState (j : Fin (N+1)) : RuntimeState (N+1) := (j,.unit)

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

private theorem run_plan (p : Plan N m) (env : RuntimeEnv) :
    (eval env (unitBlock p) >>= pure ∘ route (N+1)) =
      planStep p >>= pure ∘ Sum.map id unitState := by
  induction p generalizing env with
  | stop a => simpa only [unitBlock, planStep, pure_bind, Function.comp_apply] using run_action env (unitAction a)
  | ask op q a b c d ha hb hc hd =>
    let plans (tag pl : Bool) := if tag then (if pl then d else c) else if pl then b else a
    have written : unitBlock (.ask op q a b c d) = .case (.op (.ask op) (literal q))
        (.case (.var 0) (unitBlock (plans false false)) (unitBlock (plans false true)))
        (.case (.var 0) (unitBlock (plans true false)) (unitBlock (plans true true))) := rfl
    rw [written, at_request _ _ _ (fun tag pl => unitBlock (plans tag pl)), planStep, bind_assoc, bind_assoc]
    apply bind_congr
    intro reply
    cases reply with
    | inl p =>
      cases h : queryBit p <;> simp only [h, Bool.false_eq_true, ↓reduceIte, plans, ha, hb]
    | inr p =>
      cases h : queryBit p <;> simp only [h, Bool.false_eq_true, ↓reduceIte, plans, hc, hd]

private theorem runtime_square (rows : Fin (N+1) → Plan N m) (env : RuntimeEnv) (i : Fin (N+1)) :
    runtimeStep (unitBlock ∘ rows) env (unitState i) =
      (planStep ∘ rows) i >>= pure ∘ Sum.map id unitState :=
  run_plan (rows i) (extend env .unit)

theorem selected_unit_prefix_proof (rows : Fin (N+1) → Plan N m)
    (a : Bool → ResidualAction N m) (b : Bool) :
    prefixObserve (selectedUnitCFG rows a) b = actionPrefix rows (a b) := by
  unfold prefixObserve observeWith selectedUnitCFG selectedEntry
  rw [Semantics.Erasure.region, at_input]
  have branch : (if b then (a true).render else (a false).render) = (a b).render := by cases b <;> rfl
  rw [branch]
  change eval (extend (inputEnv b) .unit) (a b).render >>=
      (Sum.elim pure (iter (runtimeStep (unitBlock ∘ rows) (inputEnv b))) ∘ route (N+1)) = _
  have factoring :
      eval (extend (inputEnv b) .unit) (a b).render >>=
        (Sum.elim pure (iter (runtimeStep (unitBlock ∘ rows) (inputEnv b))) ∘ route (N+1)) =
      (eval (extend (inputEnv b) .unit) (a b).render >>= pure ∘ route (N+1)) >>=
        Sum.elim pure (iter (runtimeStep (unitBlock ∘ rows) (inputEnv b))) := by
    rw [bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    rfl
  rw [factoring, run_action, pure_bind]
  unfold actionPrefix
  cases he : actionResult (a b) with
  | inl r => rfl
  | inr i => exact iter_runtime (planStep ∘ rows) unitState (unitBlock ∘ rows) (inputEnv b) (runtime_square rows _) i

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
