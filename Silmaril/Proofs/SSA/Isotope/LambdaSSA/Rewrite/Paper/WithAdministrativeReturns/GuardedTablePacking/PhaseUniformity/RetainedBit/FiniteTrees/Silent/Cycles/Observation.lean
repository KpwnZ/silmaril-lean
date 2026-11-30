module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop.Reflection

import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open Silmaril.Elgot (iter LawfulElgotMonad)
open Paper.WithCaseBind.BitQuery (Trace queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open BitLoop.Prefix (prefixRequest_outcomes)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (answer bit)
open NTable.OrderedReflection (prefixObserve observeWith rawWith)
open TwoExitPoll (Result failure encodeBit)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.BitLoop
  (iter_induction iter_unfold mem_pure)
open RetainedBit (RuntimeState RuntimeEnv runtimeStep inputEnv at_input at_request iter_runtime)

variable {K N m : Nat}

private abbrev blocks (rows : Fin (N+1) → Plan N m) := fun j => unitBlock (rows j)
private abbrev stateUnit (i : Fin (N+1)) : RuntimeState (N+1) := (i,.unit)
local notation "eval" => Semantics.Erasure.region failure failure (rawWith true)
local notation "route" => Semantics.Interaction.splitTransfer

private theorem unit_cfg_prefix (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) (b : Bool) :
    prefixObserve (unitCFG rows entry) b = iter (runtimeStep (blocks rows) (inputEnv b)) (stateUnit (entry b)) := by
  unfold prefixObserve observeWith unitCFG residualEntry
  rw [Semantics.Erasure.region, at_input]
  have branch : (if b then Region.br (entry true).val (.unit : Tm Instr)
      else Region.br (entry false).val .unit) = .br (entry b).val .unit := by cases b <;> rfl
  rw [branch]
  change eval (extend (inputEnv b) .unit) (.br (entry b).val .unit) >>=
    (Sum.elim pure (iter (runtimeStep (blocks rows) (inputEnv b))) ∘ route (N+1)) = _
  simp only [Semantics.Erasure.region, Semantics.Erasure.term, pure_bind, Function.comp_apply]
  rw [show route (N+1) ((entry b).val, .unit) = .inr (stateUnit (entry b)) by
    simp [Semantics.Interaction.splitTransfer, (entry b).isLt, stateUnit]]
  rfl

private theorem run_silent_jump (rows : Fin (N+1) → Plan N m) (env : RuntimeEnv)
    {i j : Fin (N+1)} {q : Bool} (h : rows i = .stop (.jump j q)) :
    runtimeStep (blocks rows) env (stateUnit i) = pure (.inr (stateUnit j)) := by
  unfold runtimeStep
  change (eval (extend env .unit) (unitBlock (rows i)) >>= _) = _
  rw [h]
  simp [unitBlock, unitAction, ResidualAction.render, Semantics.Erasure.region, Semantics.Erasure.term,
    Semantics.Interaction.splitTransfer, j.isLt, stateUnit]

private def spinStep (_ : Unit) : Trace (Result ⊕ Unit) := pure (.inr ())

private theorem spin_iter_empty : (iter spinStep ()).outcomes = ∅ := by
  apply Set.eq_empty_of_subset_empty
  apply iter_induction spinStep (fun _ => ∅) _ _ _ ()
  · intro a t w h
    have eq := (mem_pure.1 h).1
    cases eq
  · intro a b w h
    have eq := Except.ok.inj ((mem_pure.1 h).1)
    cases eq
  · intro a next u r v h gone
    exact gone.elim

/-- A literal selected entry reaches the canonical row at position
zero. Its first and every following step are pure repeats. -/
theorem prefix_of_spin_entry_proof (rows : Fin (N+1) → Plan N m)
    (entry : Bool → Fin (N+1)) (b : Bool)
    (spin : rows 0 = spinPlan N m) (selected : entry b = 0) :
    (prefixObserve (unitCFG rows entry) b).outcomes = ∅ := by
  rw [unit_cfg_prefix, selected]
  have pureStep : runtimeStep (blocks rows) (inputEnv b) (stateUnit 0) = pure (.inr (stateUnit 0)) :=
    run_silent_jump rows (inputEnv b) spin
  have eq := iter_runtime spinStep (fun _ => stateUnit (0 : Fin (N+1))) (blocks rows) (inputEnv b)
    (fun _ => by rw [pureStep, spinStep, pure_bind]; rfl) ()
  rw [eq, spin_iter_empty]

theorem prefix_silent_jump_proof (rows : Fin (N+1) → Plan N m)
    (entry : Bool → Fin (N+1)) (b : Bool) {i j : Fin (N+1)} {q : Bool}
    (selected : entry b = i) (hop : rows i = .stop (.jump j q)) :
    prefixObserve (unitCFG rows entry) b = prefixObserve (unitCFG rows (fun _ => j)) b := by
  rw [unit_cfg_prefix, unit_cfg_prefix, selected]
  conv_lhs => rw [congrFun (LawfulElgotMonad.fixpoint (runtimeStep (blocks rows) (inputEnv b))) (stateUnit i)]
  rw [run_silent_jump rows (inputEnv b) hop, pure_bind]
  rfl

theorem prefix_request_exit_proof (rows : Fin (N+1) → Plan N m)
    (entry : Bool → Fin (N+1)) (b : Bool) {i : Fin (N+1)} {op q : Bool}
    {e : Fin m} {v : Bool} {ft tf tt : Plan N m}
    (selected : entry b = i) (row : rows i = .ask op q (.stop (.exit e v)) ft tf tt) :
    (.ok (e.val, encodeBit (bit v)), FreeMonoid.of (event op q (false,false))) ∈
      (prefixObserve (unitCFG rows entry) b).outcomes := by
  rw [unit_cfg_prefix, selected, iter_unfold]
  refine .inr (.inl ⟨_,rfl,?_⟩)
  unfold runtimeStep
  change (Except.ok (Sum.inl (e.val, encodeBit (bit v))), _) ∈
    (eval (extend (inputEnv b) .unit) (unitBlock (rows i)) >>= pure ∘ route (N+1)).outcomes
  rw [row, unitBlock]
  let arms (tag payload : Bool) : Region Instr := match tag, payload with
    | false, false => unitBlock (.stop (.exit e v) : Plan N m)
    | false, true => unitBlock ft
    | true, false => unitBlock tf
    | true, true => unitBlock tt
  change _ ∈ (eval (extend (inputEnv b) .unit) (.case (.op (.ask op) (literal q))
    (.case (.var 0) (arms false false) (arms false true))
    (.case (.var 0) (arms true false) (arms true true))) >>= pure ∘ route (N+1)).outcomes
  rw [at_request _ _ _ arms, bind_assoc, Tagged.mem_bind]
  refine .inr ⟨answer false false, _, 1, ?_, ?_, mul_one _⟩
  · rw [prefixRequest_outcomes]
    refine .inl ⟨(false,false), ?_⟩
    cases q <;> rfl
  · cases v <;>
      simp [arms, answer, bit, queryBit, unitBlock, unitAction, ResidualAction.render, literal,
        Paper.WithCaseBind.BitQuery.constructorBit, Semantics.Erasure.region, Semantics.Erasure.term,
        Semantics.Interaction.splitTransfer, encodeBit, Semantics.encodeValue, mem_pure,
        show ∀ e : Nat, ¬ N+1+e < N+1 by omega]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
