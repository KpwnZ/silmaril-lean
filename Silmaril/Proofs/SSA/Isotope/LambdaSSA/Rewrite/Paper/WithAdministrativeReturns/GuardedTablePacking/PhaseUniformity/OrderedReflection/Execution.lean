module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open Silmaril.Elgot (iter LawfulElgotMonad liftPure)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open TwoExitPoll (Atoms Result raw failure observe encodeBit eval_request_case)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer)


open ClosedTail.Example (exitRoute)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)

variable {K : Nat}

private theorem lift_local (σ : Nat → Region signature.Instr) {n j : Nat} (h : j < n) :
    Region.liftLSubstN n σ j = Region.labelId j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (Region.liftLSubstN n σ j).renameLabels Nat.succ = _
      rw [ih (by omega)]
      rfl

private theorem lift_route (n : Nat) :
    Region.liftLSubstN n (fun _ => exitRoute) n =
      .case (.var 0) (.br n .unit) (.br (n+1) .unit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Region.liftLSubstN n (fun _ => exitRoute) n).renameLabels Nat.succ = _
    rw [ih]
    rfl

private def leaf (b : NLeaf K) : Region signature.Instr :=
  match b with
  | .goto j => .br j.val (.var 0)
  | .exit => .case (.var 0) (.br (K+1) .unit) (.br (K+2) .unit)

private def row (d : NTable K) (i : Fin (K+1)) : Region signature.Instr :=
  .case (.op (.ask (d.label i)) (.var 0)) (leaf (d.branch i false)) (leaf (d.branch i true))

private theorem leaf_shape (b : NLeaf K) :
    (Region.br b.idx (.var 0)).lsubst
      (Region.liftLSubstVars (Region.liftLSubstVars (Region.liftLSubstN (K+1) (fun _ => exitRoute)))) =
      leaf b := by
  cases b with
  | exit =>
    change (Region.liftLSubstVars (Region.liftLSubstVars
      (Region.liftLSubstN (K+1) (fun _ => exitRoute))) (K+1)).substVars _ = _
    simp only [Region.liftLSubstVars, lift_route]
    rfl
  | goto j =>
    change (Region.liftLSubstVars (Region.liftLSubstVars
      (Region.liftLSubstN (K+1) (fun _ => exitRoute))) j.val).substVars _ = _
    simp only [Region.liftLSubstVars, lift_local _ j.isLt]
    rfl

private theorem table_shape (d : NTable K) :
    d.withExit exitRoute = .cfg (.br d.start.val (.var 0)) (K+1) (row d) := by
  unfold NTable.withExit NTable.source
  simp only [Region.lsubst, lift_local _ d.start.isLt]
  congr 1
  funext i
  change Region.case _ ((Region.br _ _).lsubst _) ((Region.br _ _).lsubst _) = row d i
  rw [leaf_shape, leaf_shape]
  rfl

abbrev State (K : Nat) := Fin (K+1) × Bool

private abbrev RuntimeState (K : Nat) := BlockInput (Sigma Atoms) (K+1)

private def encode (p : State K) : RuntimeState K := (p.1, encodeBit (bit p.2))

/-- The ordered exit selected by the final reply payload. -/
def result (x : Bool) : Result := (if x then 1 else 0, .unit)

private def select (b : NLeaf K) (x : Bool) : Result ⊕ State K :=
  match b with
  | .goto j => .inr (j,x)
  | .exit => .inl (result x)

local notation "eval" => Semantics.Erasure.region failure failure raw

private noncomputable def runtimeStep (d : NTable K) (env : Env (Sigma Atoms))
    (p : RuntimeState K) : Trace (Result ⊕ RuntimeState K) :=
  eval (extend env p.2) (row d p.1) >>= pure ∘ splitTransfer (K+1)

private noncomputable def step (d : NTable K) (p : State K) : Trace (Result ⊕ State K) :=
  request (d.label p.1) (bit p.2) >>= fun
    | .inl b => pure (select (d.branch p.1 false) (queryBit b))
    | .inr b => pure (select (d.branch p.1 true) (queryBit b))

/-- Complete observations from a row of the one-request table. -/
noncomputable def observations (d : NTable K) (i : Fin (K+1)) (x : Bool) :
    Set (Except Bool Result × Word) := (iter (step d) (i,x)).outcomes

private theorem run_leaf (env : Env (Sigma Atoms)) (b : NLeaf K) (x : Bool) :
    (eval (extend env (encodeBit (bit x))) (leaf b) >>= pure ∘ splitTransfer (K+1)) =
      pure (Sum.map id encode (select b x)) := by
  cases b with
  | exit =>
    cases x <;> simp [leaf, select, result, Semantics.Erasure.region, Semantics.Erasure.term,
      extend, bit, encodeBit, Silmaril.Isotope.Semantics.encodeValue, splitTransfer]
  | goto j =>
    simp [leaf, select, Semantics.Erasure.region, Semantics.Erasure.term, extend,
      splitTransfer, j.isLt, encode]

private theorem run_step (d : NTable K) (env : Env (Sigma Atoms)) (p : State K) :
    runtimeStep d env (encode p) = step d p >>= pure ∘ Sum.map id encode := by
  rcases p with ⟨i,x⟩
  simp only [runtimeStep, encode, row, step]
  rw [eval_request_case, bind_assoc, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with (u | u) <;> rcases u with (u | u) <;> cases u
  all_goals
    simp only [pure_bind, Function.comp_apply]
    first | exact run_leaf _ _ false | exact run_leaf _ _ true

theorem entry_observations (d : NTable K) (x : Bool) :
    (observe (d.withExit exitRoute) x).outcomes = observations d d.start x := by
  let env := extend (fun _ => .unit) (encodeBit (bit x))
  have run : observe (d.withExit exitRoute) x = iter (runtimeStep d env) (encode (d.start,x)) := by
    unfold observe
    rw [table_shape, Semantics.Erasure.region]
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, pure_bind, extend]
    rw [show splitTransfer (K+1) (d.start.val, encodeBit (bit x)) = .inr (encode (d.start,x)) by
      simp [splitTransfer, d.start.isLt, encode]]
    rfl
  have comm : (step d >=> liftPure (Sum.map id encode)) =
      (liftPure encode >=> runtimeStep d env) := by
    funext p
    simpa [liftPure, Bind.kleisliRight] using (run_step d env p).symm
  have eq := congrFun (LawfulElgotMonad.uniformity (step d) (runtimeStep d env) encode comm) (d.start,x)
  rw [run]
  simpa [observations, liftPure, Bind.kleisliRight] using congrArg Tagged.outcomes eq.symm

@[expose] noncomputable def afterReply (d : NTable K) (b : NLeaf K) (x : Bool) :
    Set (Except Bool Result × Word) :=
  match b with
  | .exit => {(.ok (result x), 1)}
  | .goto j => observations d j x

theorem unfold_observations (d : NTable K) (i : Fin (K+1)) (x : Bool) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ observations d i x ↔
      ∃ tag pl v, (r,v) ∈ afterReply d (d.branch i tag) pl ∧ FreeMonoid.of (event (d.label i) x (tag,pl)) * v = w := by
  unfold observations
  rw [congrFun (LawfulElgotMonad.fixpoint (step d)) (i,x)]
  simp only [step, bind_assoc]
  rw [Paper.WithCaseBind.BitQuery.Execution.bind_request]
  have reply (tag pl : Bool) (v : Word) :
      (r,v) ∈ ((match answer tag pl with
        | .inl b => pure (select (d.branch i false) (queryBit b))
        | .inr b => pure (select (d.branch i true) (queryBit b))) >>=
          Sum.elim pure (iter (step d))).outcomes ↔ (r,v) ∈ afterReply d (d.branch i tag) pl := by
    cases tag
    · cases h : d.branch i false <;> cases pl <;>
        simp [answer, bit, queryBit, select, afterReply, observations, Tagged.outcomes, Finite.outcomes_pure]
    · cases h : d.branch i true <;> cases pl <;>
        simp [answer, bit, queryBit, select, afterReply, observations, Tagged.outcomes, Finite.outcomes_pure]
  constructor
  · rintro ⟨⟨tag,pl⟩, v, h, e⟩
    exact ⟨tag, pl, v, (reply tag pl v).1 h, e⟩
  · rintro ⟨tag,pl,v,h,e⟩
    exact ⟨(tag,pl), v, (reply tag pl v).2 h, e⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
