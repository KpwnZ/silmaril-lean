module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open Silmaril.Elgot (iter LawfulElgotMonad liftPure)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open TwoExitPoll (Atoms Result failure observe encodeBit encodeAnswer)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer Bit)


open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open BitLoop.Prefix (prefixRequest_outcomes)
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
@[expose] def result (x : Bool) : Result := (if x then 1 else 0, .unit)

private def select (b : NLeaf K) (x : Bool) : Result ⊕ State K :=
  match b with
  | .goto j => .inr (j,x)
  | .exit => .inl (result x)

variable (prefixes : Bool)

local notation "eval" => Semantics.Erasure.region failure failure (rawWith prefixes)

private theorem eval_case (label : Bool) (g : value Bit) (env : Env (Sigma Atoms))
    (l r : Region signature.Instr) :
    eval (extend env (encodeBit g)) (.case (.op (.ask label) (.var 0)) l r) =
      (requestWith prefixes label g >>= fun
        | .inl x => eval (extend (extend env (encodeBit g)) (encodeBit x)) l
        | .inr x => eval (extend (extend env (encodeBit g)) (encodeBit x)) r) := by
  have interpret : rawWith prefixes (.ask label) (encodeBit g) =
      requestWith prefixes label g >>= pure ∘ encodeAnswer := by
    rcases g with u | u <;> cases u <;> rfl
  simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind, interpret, bind_assoc]
  apply bind_congr
  intro ans
  rw [show (pure ∘ encodeAnswer) ans = pure (encodeAnswer ans) from rfl, pure_bind]
  cases ans <;> rfl

private noncomputable def runtimeStep (d : NTable K) (env : Env (Sigma Atoms))
    (p : RuntimeState K) : Trace (Result ⊕ RuntimeState K) :=
  eval (extend env p.2) (row d p.1) >>= pure ∘ splitTransfer (K+1)

private noncomputable def step (d : NTable K) (p : State K) : Trace (Result ⊕ State K) :=
  requestWith prefixes (d.label p.1) (bit p.2) >>= fun
    | .inl b => pure (select (d.branch p.1 false) (queryBit b))
    | .inr b => pure (select (d.branch p.1 true) (queryBit b))

/-- Complete observations from a row of the one-request table. -/
noncomputable def observations (d : NTable K) (i : Fin (K+1)) (x : Bool) :
    Set (Except Bool Result × Word) := (iter (step prefixes d) (i,x)).outcomes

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
    runtimeStep prefixes d env (encode p) = step prefixes d p >>= pure ∘ Sum.map id encode := by
  rcases p with ⟨i,x⟩
  simp only [runtimeStep, encode, row, step]
  rw [eval_case, bind_assoc, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with (u | u) <;> rcases u with (u | u) <;> cases u
  all_goals
    simp only [pure_bind, Function.comp_apply]
    first | exact run_leaf prefixes _ _ false | exact run_leaf prefixes _ _ true

theorem entry_observationsWith (d : NTable K) (x : Bool) :
    (observeWith prefixes (d.withExit exitRoute) x).outcomes = observations prefixes d d.start x := by
  let env := extend (fun _ => .unit) (encodeBit (bit x))
  have run : observeWith prefixes (d.withExit exitRoute) x = iter (runtimeStep prefixes d env) (encode (d.start,x)) := by
    unfold observeWith
    rw [table_shape, Semantics.Erasure.region]
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, pure_bind, extend]
    rw [show splitTransfer (K+1) (d.start.val, encodeBit (bit x)) = .inr (encode (d.start,x)) by
      simp [splitTransfer, d.start.isLt, encode]]
    rfl
  have comm : (step prefixes d >=> liftPure (Sum.map id encode)) =
      (liftPure encode >=> runtimeStep prefixes d env) := by
    funext p
    simpa [liftPure, Bind.kleisliRight] using (run_step prefixes d env p).symm
  have eq := congrFun (LawfulElgotMonad.uniformity (step prefixes d) (runtimeStep prefixes d env) encode comm) (d.start,x)
  rw [run]
  simpa [observations, liftPure, Bind.kleisliRight] using congrArg Tagged.outcomes eq.symm


theorem entry_observations (d : NTable K) (x : Bool) :
    (observe (d.withExit exitRoute) x).outcomes = observations false d d.start x :=
  entry_observationsWith false d x

/-- The remainder after interpreting one reply, with a supplied family
of observations for all recurrent calls. -/
@[expose] def after (k : State K → Set (Except Bool Result × Word))
    (b : NLeaf K) (x : Bool) : Set (Except Bool Result × Word) :=
  match b with
  | .exit => {(.ok (result x), 1)}
  | .goto j => k (j, x)

@[expose] noncomputable def afterReply (d : NTable K) (b : NLeaf K) (x : Bool) :
    Set (Except Bool Result × Word) :=
  after (fun p => observations prefixes d p.1 p.2) b x

private theorem bind_requestWith {A : Type} (label x : Bool) (next : value
    _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload.Answer → Trace A)
    (r : Except Bool A) (w : Word) :
    (r,w) ∈ (requestWith prefixes label (bit x) >>= next).outcomes ↔
      (prefixes = true ∧ r = .error label ∧ w = 1) ∨
      ∃ tag pl v, (r,v) ∈ (next (answer tag pl)).outcomes ∧
        FreeMonoid.of (event label x (tag,pl)) * v = w := by
  cases prefixes
  · simpa [requestWith, event] using
      (Paper.WithCaseBind.BitQuery.Execution.bind_request label x next r w)
  · have splitRequest :
        (r,w) ∈ (requestWith true label (bit x) >>= next).outcomes ↔
          (r = .error label ∧ w = 1) ∨ (r,w) ∈ (request label (bit x) >>= next).outcomes := by
      rw [Tagged.mem_bind, Tagged.mem_bind]
      simp only [requestWith, prefixRequest_outcomes, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq,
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
    rw [splitRequest, Paper.WithCaseBind.BitQuery.Execution.bind_request]
    simp only [true_and, event]
    exact or_congr_right (⟨fun ⟨⟨tag,pl⟩,v,h,e⟩ => ⟨tag,pl,v,h,e⟩,
      fun ⟨tag,pl,v,h,e⟩ => ⟨(tag,pl),v,h,e⟩⟩)

private theorem unfold_family (d : NTable K) (i : Fin (K+1)) (x : Bool)
    (k : State K → Set (Except Bool Result × Word)) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body (step prefixes d)) k (i,x) ↔
      (prefixes = true ∧ r = .error (d.label i) ∧ w = 1) ∨
      ∃ tag pl v, (r,v) ∈ after k (d.branch i tag) pl ∧
        FreeMonoid.of (event (d.label i) x (tag,pl)) * v = w := by
  rw [Tagged.unfold_eq_bind]
  simp only [step, bind_assoc]
  rw [bind_requestWith]
  apply or_congr_right
  have reply (tag pl : Bool) (v : Word) :
      (r,v) ∈ ((match answer tag pl with
        | .inl b => pure (select (d.branch i false) (queryBit b))
        | .inr b => pure (select (d.branch i true) (queryBit b))) >>=
          Sum.elim pure (fun p => Tagged.ofOutcomes (k p))).outcomes ↔
            (r,v) ∈ after k (d.branch i tag) pl := by
    cases tag
    · cases h : d.branch i false <;> cases pl <;>
        simp [answer, bit, queryBit, select, after, Tagged.outcomes, Tagged.ofOutcomes, Finite.outcomes_pure]
    · cases h : d.branch i true <;> cases pl <;>
        simp [answer, bit, queryBit, select, after, Tagged.outcomes, Tagged.ofOutcomes, Finite.outcomes_pure]
  constructor
  · rintro ⟨tag, pl, v, h, e⟩
    exact ⟨tag, pl, v, (reply tag pl v).1 h, e⟩
  · rintro ⟨tag, pl, v, h, e⟩
    exact ⟨tag, pl, v, (reply tag pl v).2 h, e⟩

theorem unfold_observationsWith (d : NTable K) (i : Fin (K+1)) (x : Bool) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ observations prefixes d i x ↔
      (prefixes = true ∧ r = .error (d.label i) ∧ w = 1) ∨
      ∃ tag pl v, (r,v) ∈ afterReply prefixes d (d.branch i tag) pl ∧
        FreeMonoid.of (event (d.label i) x (tag,pl)) * v = w := by
  let k := fun (p : State K) => (iter (step prefixes d) p).outcomes
  have fixed : Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body (step prefixes d)) k = k := by
    rw [show k = _ from Tagged.iter_eq_lfp (step prefixes d)]
    exact OrderHom.map_lfp _
  rw [← show k (i,x) = observations prefixes d i x from rfl, ← congrFun fixed (i,x)]
  exact unfold_family prefixes d i x k r w

theorem unfold_observations (d : NTable K) (i : Fin (K+1)) (x : Bool) (r : Except Bool Result) (w : Word) :
    (r,w) ∈ observations false d i x ↔
      ∃ tag pl v, (r,v) ∈ afterReply false d (d.branch i tag) pl ∧
        FreeMonoid.of (event (d.label i) x (tag,pl)) * v = w := by
  simpa using unfold_observationsWith false d i x r w

/-- A closed set of rows with no exit arms contributes no complete observation. -/
theorem closed_no_return (d : NTable K) (closed : Fin (K+1) → Prop)
    (edges : ∀ i, closed i → ∀ tag, ∃ j, d.branch i tag = .goto j ∧ closed j)
    {i : Fin (K+1)} (hi : closed i) (x : Bool) : observations false d i x = ∅ := by
  classical
  let k (p : State K) : Set (Except Bool Result × Word) := if closed p.1 then ∅ else Set.univ
  have inv : Finite.unfoldLoop (Silmaril.Elgot.ExceptT.body (step false d)) k ≤ k := by
    rintro ⟨j,q⟩ ⟨r,w⟩ h
    by_cases hj : closed j
    · have h' := (unfold_family false d j q k r w).1 h
      rcases h' with ⟨bad, _⟩ | ⟨tag, pl, v, cont, _⟩
      · cases bad
      · obtain ⟨next, edge, hn⟩ := edges j hj tag
        rw [edge] at cont
        simp [after, k, hn] at cont
    · simp [k, hj]
  have hle := congrFun (Tagged.iter_eq_lfp (step false d)) (i,x)
  change observations false d i x = _ at hle
  rw [hle]
  apply Set.eq_empty_of_subset_empty
  simpa [k, hi] using (show _ ⊆ k (i,x) from (OrderHom.lfp_le _ inv) (i,x))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
