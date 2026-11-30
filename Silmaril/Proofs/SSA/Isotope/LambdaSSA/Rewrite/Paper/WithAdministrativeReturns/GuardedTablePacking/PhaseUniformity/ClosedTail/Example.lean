module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail.Example

open Silmaril.Elgot (iter)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
  (Atoms Result raw failure observe encodeBit eval_request_case)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

theorem closed_proof : small.ClosedTail (P := 0) large := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i tag
    fin_cases i <;> cases tag <;> rfl

private def liveRow (label : Bool) (next : Nat) : Region signature.Instr :=
  .case (.op (.ask label) (.var 0)) (.br next (.var 0))
    (.case (.var 0) (.br 2 .unit) (.br 3 .unit))

private theorem pruned_shape :
    pruned = .cfg (.br 0 (.var 0)) 2 (fun i => liveRow (small.label i) (nextRow i).val) := by
  change Region.cfg _ 2 _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

private abbrev State := BlockInput (Sigma Atoms) 2

private def state (i : Fin 2) (x : Bool) : State := (i, encodeBit (bit x))

local notation "eval" => Semantics.Erasure.region failure failure raw

private noncomputable def step (env : Env (Sigma Atoms)) (p : State) : Trace (Result ⊕ State) :=
  eval (extend env p.2) (liveRow (small.label p.1) (nextRow p.1).val) >>= pure ∘ splitTransfer 2

private def selected (i : Fin 2) (tag x : Bool) : Result ⊕ State :=
  if tag then .inl (if x then 1 else 0, .unit) else .inr (state (nextRow i) x)

private theorem run_step (env : Env (Sigma Atoms)) (i : Fin 2) (x : Bool) :
    step env (state i x) =
      (request (small.label i) (bit x) >>= fun
        | .inl b => pure (selected i false (queryBit b))
        | .inr b => pure (selected i true (queryBit b))) := by
  simp only [step, state, liveRow]
  rw [eval_request_case, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with b | b <;> rcases b with u | u <;> cases u <;> fin_cases i <;>
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, encodeBit,
      Silmaril.Isotope.Semantics.encodeValue, pure_bind, Function.comp_apply] <;>
    rfl

private theorem step_mem (env : Env (Sigma Atoms)) (i : Fin 2) (x tag pl : Bool) :
    (Silmaril.Elgot.ExceptT.distribute (ε := Bool) (.ok (selected i tag pl)),
      FreeMonoid.of (event (small.label i) x (tag, pl))) ∈
      (Silmaril.Elgot.ExceptT.body (step env) (state i x)).outcomes := by
  rw [Silmaril.Elgot.ExceptT.body, Finite.outcomes_bind_pure]
  refine ⟨(.ok (selected i tag pl), FreeMonoid.of (event (small.label i) x (tag, pl))), ?_, rfl⟩
  change (.ok (selected i tag pl), _) ∈ (step env (state i x)).outcomes
  rw [run_step, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  refine ⟨(tag, pl), 1, ?_, mul_one _⟩
  cases tag <;> cases pl <;> exact Set.mem_singleton _

theorem cycle_mem_proof (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe pruned false).outcomes := by
  let env := extend (fun _ => .unit) (encodeBit (bit false))
  have run : observe pruned false = iter (step env) (state 0 false) := by
    unfold observe
    rw [pruned_shape, Semantics.Erasure.region]
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, pure_bind]
    rfl
  rw [run]
  exact (Tagged.mem_iter _ _ _ _).2
    (.more (step_mem env 0 false false true) (.more (step_mem env 1 true false false)
      (.done (step_mem env 0 false true out))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail.Example
