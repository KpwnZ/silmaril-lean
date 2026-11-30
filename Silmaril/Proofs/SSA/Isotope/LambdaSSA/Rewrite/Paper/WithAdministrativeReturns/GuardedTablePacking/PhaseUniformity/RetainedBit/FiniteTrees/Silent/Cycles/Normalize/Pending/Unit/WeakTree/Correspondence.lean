module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Thms
public import Silmaril.Semantics.ITree.Trace.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree

open Silmaril.Elgot (iter LawfulElgotMonad liftPure)
open Silmaril.Elgot.ITree
open Paper.WithCaseBind.BitQuery (Event queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer)
open Check.Refinement.Ordered (body denote select)

variable {N m : Nat}

theorem runRegion_eq_proof (g : UnitTable N m) (a : Bool → ResidualAction N m) (q : Bool) :
    runRegion g a q = run g (a q) :=
  (Semantics.Erasure.region_tree interpretation.raw _ _).symm.trans
    (Check.Refinement.Ordered.denote_eq_erased request interpretation.raw diverge diverge
      interpretation.compatible g a q)

theorem run_exit_proof (g : UnitTable N m) (i : Fin m) (b : Bool) :
    run g (.exit i b) = ret (i.val, encodeBit (bit b)) := rfl

theorem run_spin_proof (g : UnitTable N m) : run g (.jump 0) = diverge := by
  let loop (u : Unit) : Silmaril.Elgot.ITree.Tree Events (Result ⊕ Unit) := pure (.inr u)
  have square : (loop >=> liftPure (Sum.map id (fun _ => (0 : Fin (N+1))))) =
      (liftPure (fun _ : Unit => (0 : Fin (N+1))) >=> body request g) := by
    funext u
    simp only [Bind.kleisliRight, liftPure, Function.comp_apply, loop, pure_bind]
    rfl
  have iterative := congrFun (LawfulElgotMonad.uniformity loop (body request g) (fun _ => 0) square) ()
  change iter (body request g) 0 = diverge
  simpa only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind, loop, iterate_forever]
    using iterative.symm

theorem run_request_proof (g : UnitTable N m) (i : Fin N) :
    run g (.jump i.succ) = vis (Finite.Event.ask (g.opcode i, g.query i))
      (fun reply => run g (g.reply i reply.1 reply.2)) := by
  change iter (body request g) i.succ = _
  rw [congrFun (LawfulElgotMonad.fixpoint (body request g)) i.succ]
  change (planStepWith request (g.requestRow i) >>= Sum.elim pure (iter (body request g))) = _
  rw [UnitTable.requestRow, planStepWith, bind_assoc, request, vis_bind]
  rw [show queryBit (bit (g.query i)) = g.query i from by cases g.query i <;> rfl]
  apply congrArg (vis _)
  funext reply
  obtain ⟨tag, payload⟩ := reply
  rw [pure_bind]
  have unit (x : ResidualAction N m) : unitAction (ResidualAction.toTransfer x) = x := by cases x <;> rfl
  cases tag <;> cases payload <;>
    simp only [answer, bit, queryBit, Bool.false_eq_true, ↓reduceIte, planStepWith, unit,
      run, denote, select] <;> exact pure_bind _ _

private def requestKey : Events (Bool × Bool) → RequestTag
  | .ask key => key

private theorem request_trace (key other : RequestTag) (k : Bool × Bool → Silmaril.Elgot.ITree.Tree Events Result) :
    HasTrace (vis (Finite.Event.ask (Reply := fun _ => Bool × Bool) key) k) (.request (Finite.Event.ask other)) ↔ other = key := by
  rw [hasTrace_vis_request_iff]
  constructor
  · rintro ⟨h, same⟩
    have hr : h = rfl := Subsingleton.elim _ _
    rw [hr] at same
    exact congrArg requestKey same
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem exchange_trace (key other : RequestTag) (k : Bool × Bool → Silmaril.Elgot.ITree.Tree Events Result)
    (reply : Bool × Bool) (p : FiniteTrace) :
    HasTrace (vis (Finite.Event.ask (Reply := fun _ => Bool × Bool) key) k) (.exchange (Finite.Event.ask other) reply p) ↔
      other = key ∧ HasTrace (k reply) p := by
  rw [hasTrace_vis_exchange]
  constructor
  · rintro ⟨h, same, seen⟩
    have hr : h = rfl := Subsingleton.elim _ _
    rw [hr] at same seen
    exact ⟨congrArg requestKey same, seen⟩
  · rintro ⟨rfl, seen⟩
    exact ⟨rfl, rfl, seen⟩

private theorem cons_word_ne_one (e : Event) (items : List Event) : FreeMonoid.ofList (e :: items) ≠ (1 : Word) := by
  intro eq
  have list_eq : e :: items = [] := congrArg FreeMonoid.toList eq
  cases list_eq

private theorem outcomes_trace_list (g : UnitTable N m) (r : Except RequestTag Result)
    (items : List Event) (a : ResidualAction N m) :
    (r, FreeMonoid.ofList items) ∈ (action g.row a).outcomes ↔
      HasTrace (run g a) (items.foldr prepend (endpoint r)) := by
  induction items generalizing a with
  | nil =>
    change (r, (1 : Word)) ∈ (action g.row a).outcomes ↔ HasTrace (run g a) (endpoint r)
    cases a with
    | exit e b =>
      rw [action_exit, run_exit_proof]
      cases r with
      | error key => simp [endpoint, HasTrace]
      | ok result => simp [endpoint, HasTrace, eq_comm]
    | jump j =>
      induction j using Fin.cases with
      | zero => cases r <;> simp [spin_empty g.row rfl, run_spin_proof, endpoint]
      | succ i =>
        rw [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow, pending_at_empty,
          run_request_proof]
        cases r with
        | error key => simp only [endpoint, request_trace, Except.error.injEq]
        | ok result => simp [endpoint, HasTrace]
  | cons e items ih =>
    cases a with
    | exit i b =>
      rw [action_exit, run_exit_proof]
      simp [HasTrace, prepend]
    | jump j =>
      induction j using Fin.cases with
      | zero => simp [spin_empty g.row rfl, run_spin_proof, prepend]
      | succ i =>
        rw [unit_request_outcomes, run_request_proof, List.foldr_cons, prepend, exchange_trace]
        simp only [cons_word_ne_one e items, and_false, false_or]
        constructor
        · rintro ⟨tag, pl, tail, seen, joined⟩
          have parts := List.cons.inj (congrArg FreeMonoid.toList joined)
          have tail_eq : tail = FreeMonoid.ofList items := by simpa using congrArg FreeMonoid.ofList parts.2
          rw [← parts.1]
          rw [tail_eq] at seen
          exact ⟨rfl, (ih _).1 seen⟩
        · rintro ⟨keys, seen⟩
          obtain ⟨op, query, tag, pl⟩ := e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj keys
          exact ⟨tag, pl, FreeMonoid.ofList items, (ih _).2 seen, rfl⟩

theorem outcomes_trace_proof (g : UnitTable N m) (a : ResidualAction N m) (w : Word)
    (r : Except RequestTag Result) :
    (r,w) ∈ (action g.row a).outcomes ↔ HasTrace (run g a) (trace w r) :=
  outcomes_trace_list g r w.toList a

private theorem trace_cons {A : Type} (op q : Bool) (reply : Bool × Bool) (w : Word)
    (r : Except RequestTag A) :
    trace (FreeMonoid.of (event op q reply) * w) r =
      .exchange (Finite.Event.ask (op,q)) reply (trace w r) := by
  cases reply
  rfl

theorem hasTrace_observation_proof {A : Type} (t : Silmaril.Elgot.ITree.Tree Events A)
    (p : Silmaril.Elgot.ITree.Trace Events A) :
    HasTrace t p ↔ match observation p with
      | none => True
      | some (r,w) => HasTrace t (trace w r) := by
  induction p generalizing t with
  | «prefix» => rfl
  | result r => rfl
  | request e => cases e; rfl
  | exchange e reply p ih =>
    cases e with
    | ask key =>
      obtain ⟨op,q⟩ := key
      cases view : observation p with
      | none =>
        change (∃ k, out t = Part.some (.vis (Finite.Event.ask (op,q)) k) ∧ HasTrace (k reply) p) ↔ _
        simp only [observation, view, trace, endpoint, FreeMonoid.toList_one, List.foldr_nil]
        simp only [HasTrace, ih, view, and_true]
      | some x =>
        obtain ⟨r,w⟩ := x
        change (∃ k, out t = Part.some (.vis (Finite.Event.ask (op,q)) k) ∧ HasTrace (k reply) p) ↔ _
        simp only [observation, view, trace_cons]
        simp only [HasTrace, ih, view]

theorem action_traceLE_iff_proof {M : Nat} (g : UnitTable N m) (h : UnitTable M m)
    (a : ResidualAction N m) (b : ResidualAction M m) :
    TraceLE (run g a) (run h b) ↔ (action g.row a).outcomes ⊆ (action h.row b).outcomes := by
  constructor
  · rintro below ⟨r,w⟩ seen
    exact (outcomes_trace_proof h b w r).2 (below _ ((outcomes_trace_proof g a w r).1 seen))
  · intro incl p seen
    apply (hasTrace_observation_proof (run h b) p).2
    cases view : observation p with
    | none => trivial
    | some pair =>
      obtain ⟨r,w⟩ := pair
      have traced := (hasTrace_observation_proof (run g a) p).1 seen
      rw [view] at traced
      exact (outcomes_trace_proof h b w r).1 (incl ((outcomes_trace_proof g a w r).2 traced))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
