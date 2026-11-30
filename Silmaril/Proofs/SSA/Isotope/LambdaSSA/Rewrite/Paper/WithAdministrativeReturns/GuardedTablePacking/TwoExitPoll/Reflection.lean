module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery (signature Trace queryBit request)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)

private theorem mem_pure {A : Type} {v : A} {result : Except Bool A} {w : Word} :
    (result, w) ∈ (pure v : Trace A).outcomes ↔ result = .ok v ∧ w = 1 := by
  change (result, w) ∈ ({(.ok v, 1)} : Set _) ↔ _
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]

set_option backward.isDefEq.respectTransparency false in
private theorem request_bind {A : Type} (label g : Bool) (k : value Answer → Trace A)
    (result : Except Bool A) (w : Word) :
    (result, w) ∈ (request label (bit g) >>= k).outcomes ↔
      ∃ tag payload tail, (result, tail) ∈ (k (answer tag payload)).outcomes ∧
        FreeMonoid.of (event label g (tag, payload)) * tail = w := by
  have q : queryBit (bit g) = g := by cases g <;> rfl
  rw [Tagged.mem_bind]
  constructor
  · rintro (⟨_, _, ⟨⟨_, _⟩, h⟩⟩ | ⟨r, u, tail, ⟨⟨tag, payload⟩, h⟩, rest, rfl⟩)
    · cases Prod.mk.inj h |>.1
    · have eq : ((Except.ok (answer tag payload) : Except Bool (value Answer)), FreeMonoid.of (event label g (tag, payload))) =
          (Except.ok r, u) := by simpa only [q, event] using h
      obtain ⟨hr, rfl⟩ := Prod.mk.inj eq
      cases hr
      exact ⟨tag, payload, tail, rest, rfl⟩
  · rintro ⟨tag, payload, tail, h, rfl⟩
    refine .inr ⟨answer tag payload, _, tail, ⟨(tag, payload), ?_⟩, h, rfl⟩
    simp only [q]
    rfl

private theorem round_continue (a : Poll) (tag pl : Bool) :
    a.onAnswer (answer tag pl) = a.route tag (bit pl) := by
  cases tag <;> rfl

private theorem finish_reply (a : Poll) (tag pl : Bool) :
    a.leaf (answer tag pl) = .inl (a.result tag (bit pl)) := by
  cases tag <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem round_mem (a : Poll) (g : Bool) (r : Except Bool (Result ⊕ Bool)) (w : Word) :
    (r, w) ∈ (a.round g).outcomes ↔
      (∃ pl, r = .ok (.inr pl) ∧ w = FreeMonoid.of (event a.first g (a.repeatRight, pl))) ∨
      (∃ pl tag b, r = .ok (.inl (a.result tag (bit b))) ∧
        w = FreeMonoid.of (event a.first g (!a.repeatRight, pl)) *
          FreeMonoid.of (event a.second pl (tag, b))) := by
  unfold Poll.round
  rw [request_bind]
  constructor
  · rintro ⟨tag, pl, tail, h, rfl⟩
    rw [round_continue] at h
    by_cases repeatTag : tag = a.repeatRight
    · subst tag
      simp only [Poll.route, ↓reduceIte, mem_pure] at h
      obtain ⟨hr, rfl⟩ := h
      have q : queryBit (bit pl) = pl := by cases pl <;> rfl
      exact .inl ⟨pl, by simpa only [q, event] using hr, mul_one _⟩
    · have notTag : tag = (!a.repeatRight) := by
        rcases a with ⟨first, repeats, second, swap⟩
        cases tag <;> cases repeats <;> simp_all
      rw [Poll.route, ite_eq_right repeatTag, request_bind] at h
      obtain ⟨tag', b, final, hh, rfl⟩ := h
      rw [Function.comp_apply, finish_reply, mem_pure] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact .inr ⟨pl, tag', b, rfl, by rw [mul_one, notTag]⟩
  · rintro (⟨pl, rfl, rfl⟩ | ⟨pl, tag, b, rfl, rfl⟩)
    · refine ⟨a.repeatRight, pl, 1, ?_, mul_one _⟩
      rw [round_continue, Poll.route, ite_eq_left rfl, mem_pure]
      cases pl <;> exact ⟨rfl, rfl⟩
    · refine ⟨!a.repeatRight, pl, _, ?_, rfl⟩
      have ne : (!a.repeatRight) ≠ a.repeatRight := by cases a.repeatRight <;> decide
      rw [round_continue, Poll.route, ite_eq_right ne, request_bind]
      exact ⟨tag, b, 1, by rw [Function.comp_apply, finish_reply, mem_pure]; exact ⟨rfl, rfl⟩, mul_one _⟩

private theorem feedback_mem (a : Poll) (g : Bool) (r : Except Bool Result ⊕ Bool) (w : Word) :
    (r, w) ∈ (Silmaril.Elgot.ExceptT.body a.round g).outcomes ↔
      (∃ pl, r = .inr pl ∧ w = FreeMonoid.of (event a.first g (a.repeatRight, pl))) ∨
      (∃ pl tag b, r = .inl (.ok (a.result tag (bit b))) ∧
        w = FreeMonoid.of (event a.first g (!a.repeatRight, pl)) *
          FreeMonoid.of (event a.second pl (tag, b))) := by
  rw [Silmaril.Elgot.ExceptT.body, Finite.outcomes_bind_pure]
  constructor
  · rintro ⟨⟨x, log⟩, hx, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rcases (round_mem a g x log).mp hx with ⟨pl, rfl, rfl⟩ | ⟨pl, tag, b, rfl, rfl⟩
    · exact .inl ⟨pl, rfl, rfl⟩
    · exact .inr ⟨pl, tag, b, rfl, rfl⟩
  · rintro (⟨pl, rfl, rfl⟩ | ⟨pl, tag, b, rfl, rfl⟩)
    · exact ⟨_, (round_mem a g _ _).2 (.inl ⟨pl, rfl, rfl⟩), rfl⟩
    · exact ⟨_, (round_mem a g _ _).2 (.inr ⟨pl, tag, b, rfl, rfl⟩), rfl⟩

theorem accept_mem_proof (a : Poll) (g pl tag payload : Bool) :
    (.ok (a.result tag (bit payload)), FreeMonoid.of (event a.first g (!a.repeatRight, pl)) *
      FreeMonoid.of (event a.second pl (tag, payload))) ∈ (iter a.round g).outcomes :=
  (Tagged.mem_iter _ _ _ _).2 (.done ((feedback_mem a g _ _).2 (.inr ⟨pl, tag, payload, rfl, rfl⟩)))

theorem backedge_mem_proof (a : Poll) (g again pl tag payload : Bool) :
    (.ok (a.result tag (bit payload)), FreeMonoid.of (event a.first g (a.repeatRight, again)) *
      (FreeMonoid.of (event a.first again (!a.repeatRight, pl)) *
        FreeMonoid.of (event a.second pl (tag, payload)))) ∈ (iter a.round g).outcomes :=
  (Tagged.mem_iter _ _ _ _).2
    (.more ((feedback_mem a g _ _).2 (.inl ⟨again, rfl, rfl⟩))
      ((Tagged.mem_iter _ _ _ _).1 (accept_mem_proof a again pl tag payload)))

/-- The shortest completed runs have exactly two requests. A backedge
adds at least one request before the terminating round. -/
private theorem run_short (a : Poll) {g : Bool} {r : Except Bool Result} {w : Word}
    (run : Finite.Runs (Silmaril.Elgot.ExceptT.body a.round) g r w) :
    2 ≤ w.toList.length ∧ (w.toList.length = 2 → ∃ pl tag b,
      r = .ok (a.result tag (bit b)) ∧
      w = FreeMonoid.of (event a.first g (!a.repeatRight, pl)) *
        FreeMonoid.of (event a.second pl (tag, b))) := by
  induction run with
  | @done g r w one =>
    rcases (feedback_mem a g _ _).1 one with ⟨_, h, _⟩ | ⟨pl, tag, b, h, rfl⟩
    · cases h
    · cases h
      exact ⟨by simp, fun _ => ⟨pl, tag, b, rfl, rfl⟩⟩
  | @more g next r u v edge _ ih =>
    rcases (feedback_mem a g _ _).1 edge with ⟨pl, h, rfl⟩ | ⟨_, _, _, h, _⟩
    · cases h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton]
      omega
    · cases h

theorem poll_eq_of_round_observe_proof {a b : Poll}
    (h : (iter a.round false).outcomes = (iter b.round false).outcomes) : a = b := by
  let w := FreeMonoid.of (event a.first false (!a.repeatRight, false)) *
    FreeMonoid.of (event a.second false (false, false))
  have mem : (.ok (a.result false (bit false)), w) ∈ (iter b.round false).outcomes :=
    h ▸ accept_mem_proof a false false false false
  obtain ⟨pl, tag, payload, result, word⟩ :=
    (run_short b ((Tagged.mem_iter _ _ _ _).1 mem)).2 (by simp [w])
  have logs :
      [event a.first false (!a.repeatRight, false), event a.second false (false, false)] =
      [event b.first false (!b.repeatRight, pl), event b.second pl (tag, payload)] := by
    simpa only [w, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] using
      congrArg FreeMonoid.toList word
  have first := (List.cons.inj logs).1
  have second := (List.cons.inj (List.cons.inj logs).2).1
  have hfirst : a.first = b.first := congrArg Paper.WithCaseBind.BitQuery.Event.label first
  have hrepeat : a.repeatRight = b.repeatRight := by
    have tags : (!a.repeatRight) = (!b.repeatRight) :=
      congrArg Paper.WithCaseBind.BitQuery.Event.right first
    cases ha : a.repeatRight <;> cases hb : b.repeatRight <;> simp_all
  have hsecond : a.second = b.second := congrArg Paper.WithCaseBind.BitQuery.Event.label second
  have htag := congrArg Paper.WithCaseBind.BitQuery.Event.right second
  change false = tag at htag
  subst tag
  have hexit := congrArg Prod.fst (Except.ok.inj result)
  have hswap : a.exitSwap = b.exitSwap := by
    cases ha : a.exitSwap <;> cases hb : b.exitSwap <;>
      simp [Poll.result, Poll.exit, ha, hb] at hexit ⊢
  cases a
  cases b
  simp_all

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
