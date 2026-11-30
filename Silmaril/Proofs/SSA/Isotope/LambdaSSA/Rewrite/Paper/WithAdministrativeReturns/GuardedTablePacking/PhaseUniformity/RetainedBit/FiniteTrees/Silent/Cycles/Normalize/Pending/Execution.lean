module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Observe

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending

open Silmaril.Elgot (iter LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {N m : Nat} {A : Type}

theorem selected_observe_proof (rows : Fin (N+1) → Plan N m) (seeds : Bool → ResidualAction N m) (b : Bool) :
    observe (selectedUnitCFG rows seeds) b = action rows (seeds b) :=
  selected_eval_with request raw noOutcome noOutcome (by intro op q; cases q <;> rfl) rows seeds b

theorem action_jump_proof (rows : Fin (N+1) → Plan N m) (j : Fin (N+1)) :
    action rows (.jump j) = plan rows (rows j) :=
  congrFun (LawfulElgotMonad.fixpoint (planStepWith request ∘ rows)) j

theorem action_exit_proof (rows : Fin (N+1) → Plan N m) (i : Fin m) (b : Bool) :
    (action rows (.exit i b)).outcomes = {(.ok (i.val, encodeBit (bit b)), (1 : Word))} := by
  simp [action, actionResult, Tagged.outcomes, Finite.outcomes_pure]

theorem plan_stop_proof (rows : Fin (N+1) → Plan N m) (a : Transfer N m) :
    plan rows (.stop a) = action rows (unitAction a) := by
  rw [plan, planStepWith, pure_bind]
  rfl

theorem plan_ask_proof (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m) :
    plan rows (.ask op q a b c d) = request op (bit q) >>= fun
      | .inl v => plan rows (arm false (queryBit v) a b c d)
      | .inr v => plan rows (arm true (queryBit v) a b c d) := by
  rw [plan, planStepWith, bind_assoc]
  apply bind_congr
  rintro (v|v) <;> cases h : queryBit v <;> simp [plan, arm, h]

private theorem request_error (op q : Bool) (tag : RequestTag) (w : Word) :
    (.error tag, w) ∈ (request op (bit q)).outcomes ↔ tag = (op,q) ∧ w = 1 := by
  cases q <;> simp [request, Tagged.withIncomplete, eq_comm, queryBit, bit]

private theorem request_ok (op q : Bool) (a : value Answer) (w : Word) :
    (.ok a, w) ∈ (request op (bit q)).outcomes ↔
      ∃ tag payload, a = answer tag payload ∧ w = FreeMonoid.of (event op q (tag,payload)) := by
  cases q <;> simp [request, Tagged.withIncomplete, eq_comm, queryBit, bit]

theorem request_bind_outcomes_proof (op q : Bool) (next : value Answer → Trace A)
    (r : Except RequestTag A) (w : Word) :
    (r,w) ∈ (request op (bit q) >>= next).outcomes ↔
      (r = .error (op,q) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (next (answer tag pl)).outcomes ∧
        FreeMonoid.of (event op q (tag,pl)) * tail = w := by
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨t, rfl, seen⟩ | ⟨a, u, tail, seen, rest, eq⟩)
    · obtain ⟨rfl,rfl⟩ := (request_error op q t w).1 seen
      exact .inl ⟨rfl,rfl⟩
    · obtain ⟨tag,pl,rfl,rfl⟩ := (request_ok op q a u).1 seen
      exact .inr ⟨tag,pl,tail,rest,eq⟩
  · rintro (⟨rfl,rfl⟩ | ⟨tag,pl,tail,rest,eq⟩)
    · exact .inl ⟨(op,q),rfl,(request_error op q (op,q) 1).2 ⟨rfl,rfl⟩⟩
    · exact .inr ⟨_,_,tail,(request_ok op q _ _).2 ⟨tag,pl,rfl,rfl⟩,rest,eq⟩

theorem plan_ask_outcomes_proof (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m)
    (r : Except RequestTag Result) (w : Word) :
    (r,w) ∈ (plan rows (.ask op q a b c d)).outcomes ↔
      (r = .error (op,q) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (plan rows (arm tag pl a b c d)).outcomes ∧
        FreeMonoid.of (event op q (tag,pl)) * tail = w := by
  rw [plan_ask_proof, request_bind_outcomes_proof]
  apply or_congr_right
  have selected (tag pl : Bool) :
      (match answer tag pl with
      | .inl v => plan rows (arm false (queryBit v) a b c d)
      | .inr v => plan rows (arm true (queryBit v) a b c d)) = plan rows (arm tag pl a b c d) := by
    cases tag <;> cases pl <;> rfl
  constructor
  · rintro ⟨tag,pl,tail,h,eq⟩
    rw [selected] at h
    exact ⟨tag,pl,tail,h,eq⟩
  · rintro ⟨tag,pl,tail,h,eq⟩
    exact ⟨tag,pl,tail,by rw [selected]; exact h,eq⟩

private theorem exchange_ne_one {op q tag pl : Bool} {w : Word} :
    FreeMonoid.of (event op q (tag,pl)) * w ≠ 1 :=
  fun eq => by cases congrArg FreeMonoid.toList eq

theorem pending_at_empty_proof (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m)
    (r : Except RequestTag Result) :
    (r, (1 : Word)) ∈ (plan rows (.ask op q a b c d)).outcomes ↔ r = .error (op,q) := by
  rw [plan_ask_outcomes_proof]
  constructor
  · rintro (⟨eq,_⟩ | ⟨_,_,_,_,eq⟩)
    · exact eq
    · exact (exchange_ne_one eq).elim
  · intro eq
    exact .inl ⟨eq,rfl⟩

theorem exchange_reply_proof (rows : Fin (N+1) → Plan N m) (op q : Bool) (a b c d : Plan N m)
    (tag pl : Bool) (r : Except RequestTag Result) (w : Word) :
    (r, FreeMonoid.of (event op q (tag,pl)) * w) ∈ (plan rows (.ask op q a b c d)).outcomes ↔
      (r,w) ∈ (plan rows (arm tag pl a b c d)).outcomes := by
  rw [plan_ask_outcomes_proof]
  constructor
  · rintro (⟨_,eq⟩ | ⟨tag',pl',tail,h,eq⟩)
    · exact (exchange_ne_one eq).elim
    · have parts := List.cons.inj (congrArg FreeMonoid.toList eq)
      obtain ⟨rfl,rfl⟩ : tag' = tag ∧ pl' = pl := by simpa [event] using parts.1
      have same : tail = w := by simpa using congrArg FreeMonoid.ofList parts.2
      exact same ▸ h
  · intro h
    exact .inr ⟨tag,pl,w,h,rfl⟩

theorem request_eq_iff_step_proof {M : Nat} (rows : Fin (N+1) → Plan N m) (other : Fin (M+1) → Plan M m)
    (op q op' q' : Bool) (a b c d : Plan N m) (a' b' c' d' : Plan M m) :
    plan rows (.ask op q a b c d) = plan other (.ask op' q' a' b' c' d') ↔
      op = op' ∧ q = q' ∧
        ∀ tag pl, plan rows (arm tag pl a b c d) = plan other (arm tag pl a' b' c' d') := by
  constructor
  · intro same
    have seen := (pending_at_empty_proof rows op q a b c d (.error (op,q))).2 rfl
    rw [same, pending_at_empty_proof] at seen
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.error.inj seen)
    refine ⟨rfl,rfl,fun tag pl => ?_⟩
    apply Tagged.outcomes_injective
    ext ⟨r,w⟩
    rw [← exchange_reply_proof rows op q a b c d tag pl,
      ← exchange_reply_proof other op q a' b' c' d' tag pl, same]
  · rintro ⟨rfl,rfl,arms⟩
    rw [plan_ask_proof, plan_ask_proof]
    apply bind_congr
    rintro (v | v)
    · exact arms false (queryBit v)
    · exact arms true (queryBit v)

theorem reaches_pending_proof {rows : Fin (N+1) → Plan N m}
    {p : Plan N m} {w : Word} {tag : RequestTag} (path : ReachesPending rows p w tag) :
    (.error tag,w) ∈ (plan rows p).outcomes := by
  induction path with
  | here op q a b c d => exact (pending_at_empty_proof rows op q a b c d _).2 rfl
  | exchange path ih => exact (exchange_reply_proof rows _ _ _ _ _ _ _ _ _ _).2 ih
  | jump path ih => rw [plan_stop_proof, unitAction, action_jump_proof]; exact ih

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
