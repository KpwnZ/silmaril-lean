module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Reflection
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open Silmaril.Elgot (iter LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (Trace queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open NTable.OrderedReflection (prefixObserve observeWith rawWith)
open TwoExitPoll (Result failure encodeBit)
open BitLoop.Prefix (prefixRequest)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

variable {N M m : Nat}

local notation "eval" => Semantics.Erasure.region failure failure (rawWith true)
local notation "route" => Semantics.Interaction.splitTransfer

private def outcome : ResidualAction N m → Result ⊕ Fin (N+1)
  | .exit e b => .inl (e.val, encodeBit (bit b))
  | .jump j => .inr j

private noncomputable def step (g : ResidualGraph N m) (i : Fin (N+1)) : Trace (Result ⊕ Fin (N+1)) :=
  prefixRequest (g.opcode i) (bit (g.query i)) >>= fun
    | .inl p => pure (outcome (g.action i false (queryBit p)))
    | .inr p => pure (outcome (g.action i true (queryBit p)))

private def unitState (j : Fin (N+1)) : RuntimeState (N+1) := (j,.unit)

private theorem run_transfer (env : RuntimeEnv) (a : ResidualAction N m) :
    (eval env a.render >>= pure ∘ route (N+1)) = pure (Sum.map id unitState (outcome a)) := by
  cases a with
  | exit e b =>
    cases b <;> simp [ResidualAction.render, outcome, Semantics.Erasure.region, Semantics.Erasure.term,
      literal, Paper.WithCaseBind.BitQuery.constructorBit, Semantics.Interaction.splitTransfer, encodeBit, bit,
      Semantics.encodeValue, show ∀ e : Nat, ¬ N+1+e < N+1 by omega]
  | jump j =>
    simp [ResidualAction.render, outcome, Semantics.Erasure.region, Semantics.Erasure.term,
      Semantics.Interaction.splitTransfer, j.isLt, unitState]

private theorem runtime_square (g : ResidualGraph N m) (env : RuntimeEnv) (i : Fin (N+1)) :
    runtimeStep g.block env (unitState i) = step g i >>= pure ∘ Sum.map id unitState := by
  unfold runtimeStep
  change (eval (extend env .unit) (g.block i) >>= _) = _
  unfold ResidualGraph.block step
  rw [at_request _ _ _ (fun tag pl => (g.action i tag pl).render), bind_assoc, bind_assoc]
  apply bind_congr
  intro reply
  cases reply with
  | inl p =>
    simpa only [pure_bind, Function.comp_apply] using run_transfer _ (g.action i false (queryBit p))
  | inr p =>
    simpa only [pure_bind, Function.comp_apply] using run_transfer _ (g.action i true (queryBit p))

private noncomputable def seedTrace (g : ResidualGraph N m) (a : ResidualAction N m) : Trace Result :=
  Sum.elim pure (iter (step g)) (outcome a)

/-- The literal evaluator takes the selected entry transfer before
making any request. For a jump the incoming Unit and the closed row
operands remove all dependence on the captured public Bit. -/
private theorem selected_prefix (g : ResidualGraph N m) (a : Bool → ResidualAction N m) (b : Bool) :
    prefixObserve (selectedCFG g a) b = seedTrace g (a b) := by
  unfold prefixObserve observeWith selectedCFG selectedEntry
  rw [Semantics.Erasure.region, at_input]
  have branch : (if b then (a true).render else (a false).render) = (a b).render := by cases b <;> rfl
  rw [branch]
  change eval (extend (inputEnv b) .unit) (a b).render >>=
      (Sum.elim pure (iter (runtimeStep g.block (inputEnv b))) ∘ route (N+1)) = _
  have evalSeed := run_transfer (extend (inputEnv b) .unit) (a b)
  have factoring :
      eval (extend (inputEnv b) .unit) (a b).render >>=
        (Sum.elim pure (iter (runtimeStep g.block (inputEnv b))) ∘ route (N+1)) =
      (eval (extend (inputEnv b) .unit) (a b).render >>= pure ∘ route (N+1)) >>=
        Sum.elim pure (iter (runtimeStep g.block (inputEnv b))) := by
    rw [bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    rfl
  rw [factoring, evalSeed, pure_bind]
  unfold seedTrace
  cases h : outcome (a b) with
  | inl r => rfl
  | inr i => exact iter_runtime (step g) unitState g.block (inputEnv b) (runtime_square g _) i

theorem selected_prefix_constant_proof (g : ResidualGraph N m) (a : Bool → ResidualAction N m) (b q : Bool) :
    prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG g (fun _ => a b)) q :=
  (selected_prefix g a b).trans (selected_prefix g (fun _ => a b) q).symm

private theorem seed_empty (g : ResidualGraph N m) (j : Fin (N+1)) (r : Except Bool Result) :
    (r, (1 : Word)) ∈ (seedTrace g (.jump j)).outcomes ↔ r = .error (g.opcode j) := by
  change (r, (1 : Word)) ∈ (iter (step g) j).outcomes ↔ _
  rw [congrFun (LawfulElgotMonad.fixpoint (step g)) j]
  simp only [step, bind_assoc]
  rw [pending_or_bind, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  constructor
  · rintro (⟨eq,_⟩ | ⟨⟨tag,pl⟩, w, _, hw⟩)
    · exact eq
    · exact (one_ne_exchange hw.symm).elim
  · intro eq
    exact Or.inl ⟨eq,rfl⟩

theorem selected_empty_success_proof (g : ResidualGraph N m) (a : Bool → ResidualAction N m)
    (b : Bool) (r : Result) :
    (.ok r, (1 : Word)) ∈ (prefixObserve (selectedCFG g a) b).outcomes ↔
      ∃ e p, a b = .exit e p ∧ r = (e.val, encodeBit (bit p)) := by
  rw [selected_prefix]
  cases h : a b with
  | exit e p =>
    change (.ok r, (1 : Word)) ∈ (pure (.ok (e.val, encodeBit (bit p))) : Finite Word (Except Bool Result)).outcomes ↔ _
    simp only [Finite.outcomes_pure, Set.mem_singleton_iff, Prod.mk.injEq, Except.ok.injEq, and_true]
    refine ⟨fun eq => ⟨e,p,rfl,eq⟩, ?_⟩
    rintro ⟨e',p',same,eq⟩
    cases same
    exact eq
  | jump i =>
    simp only [seed_empty, reduceCtorEq, false_and, exists_false]

theorem selected_pending_proof (g : ResidualGraph N m) (a : Bool → ResidualAction N m)
    (b : Bool) (l : Bool) :
    (.error l, (1 : Word)) ∈ (prefixObserve (selectedCFG g a) b).outcomes ↔
      ∃ j, a b = .jump j ∧ g.opcode j = l := by
  rw [selected_prefix]
  cases h : a b with
  | exit e p =>
    simp [seedTrace, outcome, Tagged.outcomes, Finite.outcomes_pure]
  | jump i =>
    simp only [seed_empty, Except.error.injEq]
    refine ⟨fun eq => ⟨i,rfl,eq.symm⟩, ?_⟩
    rintro ⟨j,same,eq⟩
    cases same
    exact eq.symm

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
