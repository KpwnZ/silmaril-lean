module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Example.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.Common

/-! # A productive entry with a visible nonterminating arm -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection.PrefixExample

open TwoExitPoll (observe Result)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open ClosedTail.Example (exitRoute exitRoute_typed UnitExits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

theorem no_loop_access_proof (label : Bool) : ¬ ExitAccess (table label) 1 := by
  have stays (i : Fin 2) (tag : Bool) (hi : i = 1) : (table label).branch i tag = .goto 1 := by
    subst i
    cases tag <;> rfl
  have avoids {i : Fin 2} (access : ExitAccess (table label) i) : i ≠ 1 := by
    induction access with
    | @exit i tag edge =>
      intro atLoop
      rw [stays i tag atLoop] at edge
      cases edge
    | @jump i j tag edge _ ih =>
      intro atLoop
      rw [stays i tag atLoop] at edge
      exact ih (NLeaf.goto.inj edge).symm
  exact fun access => avoids access rfl

private theorem loop_empty (label q : Bool) :
    observations false (table label) 1 q = ∅ :=
  closed_no_return _ (· = 1) (fun i hi tag => by subst i; exact ⟨1, by cases tag <;> rfl, rfl⟩) rfl q

private theorem entry_complete (label q : Bool) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ (observe (written label) q).outcomes ↔
      ∃ pl, r = .ok (result pl) ∧ w = FreeMonoid.of (event false q (true,pl)) := by
  rw [written, entry_observations, unfold_observations]
  constructor
  · rintro ⟨tag, pl, v, h, hw⟩
    cases tag
    · change (r,v) ∈ observations false (table label) 1 pl at h
      rw [loop_empty] at h
      exact h.elim
    · have he : (r,v) ∈ {((Except.ok (result pl) : Except Bool Result), (1 : Word))} := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 he)
      change FreeMonoid.of (event false q (true,pl)) * 1 = w at hw
      exact ⟨pl, rfl, by simpa using hw.symm⟩
  · rintro ⟨pl, rfl, rfl⟩
    exact ⟨true, pl, 1, Set.mem_singleton _, mul_one _⟩

theorem complete_eq_proof (q : Bool) : observe (written false) q = observe (written true) q := by
  apply Tagged.outcomes_injective
  ext p
  obtain ⟨r,w⟩ := p
  rw [entry_complete, entry_complete]

theorem productive_proof (label q out : Bool) :
    (.ok ((if out then 1 else 0), .unit), FreeMonoid.of (event false q (true,out))) ∈
      (observe (written label) q).outcomes :=
  (entry_complete label q _ _).2 ⟨out, rfl, rfl⟩

theorem loop_prefix_proof (q : Bool) :
    (.error false, loopWord q) ∈ (prefixObserve (written false) q).outcomes := by
  change _ ∈ (observeWith true ((table false).withExit exitRoute) q).outcomes
  rw [entry_observationsWith]
  apply (prefix_exchange_iff (d := table false) (i := 0) q false true _ _).2
  change (.error false, FreeMonoid.of (event false true (true, false)) * 1) ∈
    observations true (table false) 1 true
  apply (prefix_exchange_iff (d := table false) (i := 1) true true false _ _).2
  exact (prefix_at_pending (d := table false) (i := 1) false false).2 rfl

theorem loop_prefix_absent_proof (q : Bool) :
    (.error false, loopWord q) ∉ (prefixObserve (written true) q).outcomes := by
  change _ ∉ (observeWith true ((table true).withExit exitRoute) q).outcomes
  rw [entry_observationsWith]
  intro h
  have tail := (prefix_exchange_iff (d := table true) (i := 0) q false true _ _).1 h
  change (.error false, FreeMonoid.of (event false true (true, false)) * 1) ∈
    observations true (table true) 1 true at tail
  rcases (unfold_observationsWith true (table true) 1 true _ _).1 tail with
    ⟨_, label, _⟩ | ⟨_, _, v, _, eq⟩
  · cases label
  · have words := congrArg FreeMonoid.toList eq
    have heads := (List.cons.inj words).1
    have wrong := congrArg Paper.WithCaseBind.BitQuery.Event.label heads
    contradiction

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection.PrefixExample
