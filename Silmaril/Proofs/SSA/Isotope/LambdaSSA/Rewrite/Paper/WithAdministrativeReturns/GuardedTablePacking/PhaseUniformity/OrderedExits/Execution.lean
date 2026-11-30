module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open Silmaril.Elgot (iter LawfulElgotMonad liftPure)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open NTable.OrderedReflection (prefixObserve observeWith rawWith requestWith)
open TwoExitPoll (Atoms Result failure encodeBit encodeAnswer)
open BitLoop.Prefix (prefixRequest prefixRequest_outcomes)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit answer Answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K m : Nat}

private abbrev State (K : Nat) := Fin (K+1) × Bool
private abbrev RuntimeState (K : Nat) := BlockInput (Sigma Atoms) (K+1)

private def encode (p : State K) : RuntimeState K := (p.1, encodeBit (bit p.2))

/-- Observe the original outward index paired with the actual reply Bit. -/
@[expose] def returned (i : Fin m) (p : Bool) : Result := (i.val, encodeBit (bit p))

private def select (b : Leaf K m) (x : Bool) : Result ⊕ State K :=
  match b with
  | .jump j => .inr (j,x)
  | .exit i => .inl (returned i x)

local notation "eval" => Semantics.Erasure.region failure failure (rawWith true)

private noncomputable def runtimeStep (d : Table K m) (env : Env (Sigma Atoms))
    (p : RuntimeState K) : Trace (Result ⊕ RuntimeState K) :=
  eval (extend env p.2) (d.blocks p.1) >>= pure ∘ splitTransfer (K+1)

private noncomputable def step (d : Table K m) (p : State K) : Trace (Result ⊕ State K) :=
  prefixRequest (d.label p.1) (bit p.2) >>= fun
    | .inl b => pure (select (d.branch p.1 false) (queryBit b))
    | .inr b => pure (select (d.branch p.1 true) (queryBit b))

noncomputable def observations (d : Table K m) (i : Fin (K+1)) (x : Bool) :
    Set (Except Bool Result × Word) := (iter (step d) (i,x)).outcomes

private theorem eval_case (label : Bool) (g : value Bit) (env : Env (Sigma Atoms))
    (l r : Region signature.Instr) :
    eval (extend env (encodeBit g)) (.case (.op (.ask label) (.var 0)) l r) =
      (prefixRequest label g >>= fun
        | .inl x => eval (extend (extend env (encodeBit g)) (encodeBit x)) l
        | .inr x => eval (extend (extend env (encodeBit g)) (encodeBit x)) r) := by
  have interpret : rawWith true (.ask label) (encodeBit g) =
      prefixRequest label g >>= pure ∘ encodeAnswer := by
    rcases g with u | u <;> cases u <;> rfl
  simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind, interpret, bind_assoc]
  apply bind_congr
  intro ans
  rw [show (pure ∘ encodeAnswer) ans = pure (encodeAnswer ans) from rfl, pure_bind]
  cases ans <;> rfl

private theorem run_leaf (env : Env (Sigma Atoms)) (b : Leaf K m) (x : Bool) :
    (eval (extend env (encodeBit (bit x))) (.br b.index (.var 0)) >>= pure ∘ splitTransfer (K+1)) =
      pure (Sum.map id encode (select b x)) := by
  cases b with
  | exit i =>
    simp [Leaf.index, select, returned, Semantics.Erasure.region, Semantics.Erasure.term,
      extend, splitTransfer, show ¬ K+1+i.val < K+1 by omega]
  | jump j =>
    simp [Leaf.index, select, Semantics.Erasure.region, Semantics.Erasure.term, extend,
      splitTransfer, j.isLt, encode]

private theorem run_step (d : Table K m) (env : Env (Sigma Atoms)) (p : State K) :
    runtimeStep d env (encode p) = step d p >>= pure ∘ Sum.map id encode := by
  rcases p with ⟨i,x⟩
  simp only [runtimeStep, encode, Table.blocks, step]
  rw [eval_case, bind_assoc, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with (u | u) <;> rcases u with (u | u) <;> cases u
  · simp only [pure_bind, Function.comp_apply]
    exact run_leaf (extend env (encodeBit (bit x))) (d.branch i false) false
  · simp only [pure_bind, Function.comp_apply]
    exact run_leaf (extend env (encodeBit (bit x))) (d.branch i false) true
  · simp only [pure_bind, Function.comp_apply]
    exact run_leaf (extend env (encodeBit (bit x))) (d.branch i true) false
  · simp only [pure_bind, Function.comp_apply]
    exact run_leaf (extend env (encodeBit (bit x))) (d.branch i true) true

theorem entry_observations_proof (d : Table K m) (q : Bool) :
    (prefixObserve d.source q).outcomes = observations d d.start q := by
  let env := extend (fun _ => .unit) (encodeBit (bit q))
  have run : prefixObserve d.source q = iter (runtimeStep d env) (encode (d.start,q)) := by
    unfold prefixObserve observeWith Table.source Table.entry
    rw [Semantics.Erasure.region]
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, pure_bind, extend]
    rw [show splitTransfer (K+1) (d.start.val, encodeBit (bit q)) = .inr (encode (d.start,q)) by
      simp [splitTransfer, d.start.isLt, encode]]
    rfl
  have comm : (step d >=> liftPure (Sum.map id encode)) = (liftPure encode >=> runtimeStep d env) := by
    funext p
    simpa [liftPure, Bind.kleisliRight] using (run_step d env p).symm
  have eq := congrFun (LawfulElgotMonad.uniformity (step d) (runtimeStep d env) encode comm) (d.start,q)
  rw [run]
  simpa [observations, liftPure, Bind.kleisliRight] using congrArg Tagged.outcomes eq.symm

@[expose] noncomputable def after (d : Table K m) (b : Leaf K m) (p : Bool) :
    Set (Except Bool Result × Word) :=
  match b with
  | .exit i => {(.ok (returned i p), 1)}
  | .jump j => observations d j p

private theorem bind_prefix {A : Type} (label q : Bool) (next : value Answer → Trace A)
    (r : Except Bool A) (w : Word) :
    (r,w) ∈ (prefixRequest label (bit q) >>= next).outcomes ↔
      (r = .error label ∧ w = 1) ∨ (r,w) ∈ (request label (bit q) >>= next).outcomes := by
  rw [Tagged.mem_bind, Tagged.mem_bind]
  simp only [prefixRequest_outcomes, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq,
    Except.error.injEq, reduceCtorEq, false_and, or_false]
  constructor
  · rintro (⟨t, h, hmem | ⟨rfl, rfl⟩⟩ | hex)
    · exact Or.inr (Or.inl ⟨t, h, hmem⟩)
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr (Or.inr hex)
  · rintro (⟨rfl, rfl⟩ | ⟨t, h, ht⟩ | hex)
    · exact Or.inl ⟨label, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨t, h, Or.inl ht⟩
    · exact Or.inr hex

theorem unfold_observations (d : Table K m) (i : Fin (K+1)) (x : Bool) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ observations d i x ↔
      (r = .error (d.label i) ∧ w = 1) ∨
      ∃ tag pl v, (r,v) ∈ after d (d.branch i tag) pl ∧
        FreeMonoid.of (event (d.label i) x (tag,pl)) * v = w := by
  unfold observations
  rw [congrFun (LawfulElgotMonad.fixpoint (step d)) (i,x)]
  simp only [step, bind_assoc]
  rw [bind_prefix, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  apply or_congr_right
  have reply (tag pl : Bool) (v : Word) :
      (r,v) ∈ ((match answer tag pl with
        | .inl b => pure (select (d.branch i false) (queryBit b))
        | .inr b => pure (select (d.branch i true) (queryBit b))) >>=
           Sum.elim pure (iter (step d))).outcomes ↔ (r,v) ∈ after d (d.branch i tag) pl := by
    cases tag
    · cases h : d.branch i false <;> cases pl <;>
        simp [answer, bit, queryBit, select, after, observations, Tagged.outcomes, Finite.outcomes_pure]
    · cases h : d.branch i true <;> cases pl <;>
        simp [answer, bit, queryBit, select, after, observations, Tagged.outcomes, Finite.outcomes_pure]
  constructor
  · rintro ⟨⟨tag,pl⟩, v, h, e⟩
    exact ⟨tag, pl, v, (reply tag pl v).1 h, e⟩
  · rintro ⟨tag,pl,v,h,e⟩
    exact ⟨(tag,pl), v, (reply tag pl v).2 h, e⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
