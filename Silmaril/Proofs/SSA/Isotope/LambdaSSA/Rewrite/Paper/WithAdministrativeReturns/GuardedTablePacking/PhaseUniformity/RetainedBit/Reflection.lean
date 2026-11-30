module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open Silmaril.Elgot (iter LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Result)
open BitLoop.Prefix (prefixRequest prefixRequest_outcomes)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer Answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K L m : Nat} {t : Table K m} {u : Table L m}

private theorem pending_or_bind (l q : Bool) (k : value Answer → Trace Result)
    (r : Except Bool Result) (w : Word) :
    (r,w) ∈ (prefixRequest l (bit q) >>= k).outcomes ↔
      (r = .error l ∧ w = 1) ∨ (r,w) ∈ (request l (bit q) >>= k).outcomes := by
  rw [Tagged.mem_bind, Tagged.mem_bind]
  simp only [prefixRequest_outcomes, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq,
    Except.error.injEq, reduceCtorEq, false_and, or_false]
  constructor
  · rintro (⟨v, h, hmem | ⟨rfl,rfl⟩⟩ | hex)
    · exact Or.inr (Or.inl ⟨v, h, hmem⟩)
    · exact Or.inl ⟨h,rfl⟩
    · exact Or.inr (Or.inr hex)
  · rintro (⟨rfl,rfl⟩ | ⟨v, h, hmem⟩ | hex)
    · exact Or.inl ⟨l, rfl, Or.inr ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨v, h, Or.inl hmem⟩
    · exact Or.inr hex

theorem observation_proof (t : Table K m) (s : State K) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ t.observations s ↔ (r = .error (t.label s.1) ∧ w = 1) ∨
      ∃ tag pl v, (r,v) ∈ t.after (follow (t.action s.1 s.2 tag pl)) ∧
        FreeMonoid.of (event (t.label s.1) (t.query s.1 s.2) (tag,pl)) * v = w := by
  unfold Table.observations
  rw [congrFun (LawfulElgotMonad.fixpoint t.step) s]
  simp only [Table.step, bind_assoc]
  rw [pending_or_bind, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  apply or_congr_right
  have reply (tag pl : Bool) (v : Word) :
      (r,v) ∈ ((match answer tag pl with
        | .inl b => pure (follow (t.action s.1 s.2 false (queryBit b)))
        | .inr b => pure (follow (t.action s.1 s.2 true (queryBit b)))) >>=
          Sum.elim pure (iter t.step) : Trace Result).outcomes ↔
      (r,v) ∈ t.after (follow (t.action s.1 s.2 tag pl)) := by
    have run (a : Result ⊕ State K) :
        (r,v) ∈ (Sum.elim pure (iter t.step) a : Trace Result).outcomes ↔ (r,v) ∈ t.after a := by
      cases a <;> simp [Table.after, Table.observations, Tagged.outcomes, Finite.outcomes_pure]
    cases tag <;> cases pl <;> simpa [answer, bit, queryBit] using run (follow (t.action s.1 s.2 _ _))
  constructor
  · rintro ⟨⟨tag,pl⟩, v, h, e⟩
    exact ⟨tag, pl, v, (reply tag pl v).1 h, e⟩
  · rintro ⟨tag,pl,v,h,e⟩
    exact ⟨(tag,pl), v, (reply tag pl v).2 h, e⟩

private theorem one_ne_exchange {l q tag pl : Bool} {v : Word} :
    (1 : Word) ≠ FreeMonoid.of (event l q (tag,pl)) * v :=
  fun e => by
    have eq := congrArg FreeMonoid.toList e
    cases eq

private theorem cancel_exchange {l l' q q' tag tag' pl pl' : Bool} {v v' : Word}
    (e : FreeMonoid.of (event l q (tag,pl)) * v = FreeMonoid.of (event l' q' (tag',pl')) * v') :
    q = q' ∧ tag = tag' ∧ pl = pl' ∧ v = v' := by
  have h := List.cons.inj (congrArg FreeMonoid.toList e)
  have head : l = l' ∧ q = q' ∧ tag = tag' ∧ pl = pl' := by simpa [event] using h.1
  exact ⟨head.2.1,head.2.2.1,head.2.2.2,by simpa using congrArg FreeMonoid.ofList h.2⟩

theorem exchange_proof (t : Table K m) (s : State K) (tag pl : Bool)
    (r : Except Bool Result) (w : Word) :
    (r, FreeMonoid.of (event (t.label s.1) (t.query s.1 s.2) (tag,pl)) * w) ∈ t.observations s ↔
      (r,w) ∈ t.after (follow (t.action s.1 s.2 tag pl)) := by
  rw [observation_proof]
  constructor
  · rintro (⟨_,e⟩ | ⟨tag',pl',v,h,e⟩)
    · exact (one_ne_exchange e.symm).elim
    · obtain ⟨_, rfl, rfl, rfl⟩ := cancel_exchange e
      exact h
  · intro h
    exact Or.inr ⟨tag,pl,w,h,rfl⟩

private theorem pending (t : Table K m) (s : State K) :
    (.error (t.label s.1), 1) ∈ t.observations s :=
  (observation_proof t s _ _).2 (Or.inl ⟨rfl,rfl⟩)

private theorem no_immediate_return (t : Table K m) (s : State K) (r : Result) :
    (.ok r, 1) ∉ t.observations s := by
  intro h
  rcases (observation_proof t s _ _).1 h with ⟨e, _⟩ | ⟨_,_,_,_,e⟩
  · cases e
  · exact one_ne_exchange e.symm

private theorem after_witness (t : Table K m) (a : Result ⊕ State K) :
    ∃ r, (r,1) ∈ t.after a := by
  cases a with
  | inl result => exact ⟨.ok result, Set.mem_singleton _⟩
  | inr s => exact ⟨.error (t.label s.1), pending t s⟩

private theorem after_subset {s : State K} {v : State L}
    (h : t.observations s ⊆ u.observations v) (tag pl : Bool) :
    t.after (follow (t.action s.1 s.2 tag pl)) ⊆ u.after (follow (u.action v.1 v.2 tag pl)) := by
  rintro ⟨r,w⟩ hw
  have seen := h ((observation_proof t s r _).2 (Or.inr ⟨tag,pl,w,hw,rfl⟩))
  rcases (observation_proof u v r _).1 seen with ⟨_,e⟩ | ⟨tag',pl',w',ht,e⟩
  · exact (one_ne_exchange e.symm).elim
  · obtain ⟨_, rfl, rfl, rfl⟩ := cancel_exchange e
    exact ht

private theorem actions_match {a : Result ⊕ State K} {b : Result ⊕ State L}
    (h : t.after a = u.after b) :
    Sum.LiftRel Eq (fun s v => t.observations s = u.observations v) a b := by
  cases a with
  | inl r =>
    have hx := h.subset (show (.ok r, (1 : Word)) ∈ t.after (.inl r) from Set.mem_singleton _)
    cases b with
    | inl s =>
      have eq := Set.mem_singleton_iff.1 hx
      exact .inl (Except.ok.inj (congrArg Prod.fst eq))
    | inr v => exact (no_immediate_return u v r hx).elim
  | inr s =>
    cases b with
    | inl r => exact (no_immediate_return t s r (h.symm.subset (Set.mem_singleton _))).elim
    | inr v => exact .inr h

theorem residual_bisimulation_proof (t : Table K m) (u : Table L m) :
    Bisimulation t u (fun s v => t.observations s = u.observations v) where
  opcode s v h := by
    have seen := h.subset (pending t s)
    rcases (observation_proof u v _ _).1 seen with ⟨eq,_⟩ | ⟨_,_,_,_,e⟩
    · exact Except.error.inj eq
    · exact (one_ne_exchange e.symm).elim
  query s v h := by
    obtain ⟨r, hr⟩ := after_witness t (follow (t.action s.1 s.2 false false))
    have seen := h.subset ((observation_proof t s r _).2 (Or.inr ⟨false,false,1,hr,rfl⟩))
    rcases (observation_proof u v _ _).1 seen with ⟨_,e⟩ | ⟨_,_,_,_,e⟩
    · exact (one_ne_exchange e.symm).elim
    · exact (cancel_exchange e).1.symm
  reply _ _ h tag pl :=
    actions_match (Set.Subset.antisymm (after_subset h.subset tag pl) (after_subset h.symm.subset tag pl))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
