module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example

open Silmaril.Elgot (iter)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (event)
open TwoExitPoll (Atoms Result raw failure observe encodeBit eval_request_case)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

private def leaf (i : Fin 5) (tag : Bool) : Region signature.Instr :=
  match original.branch i tag with
  | .goto j => .br j.val (.var 0)
  | .exit => .case (.var 0) (.br 5 .unit) (.br 6 .unit)

private def row (i : Fin 5) : Region signature.Instr :=
  .case (.op (.ask (original.label i)) (.var 0)) (leaf i false) (leaf i true)

private theorem original_shape :
    before = .cfg (.br 0 (.var 0)) 5 row := by
  change Region.cfg _ 5 _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

private abbrev State := BlockInput (Sigma Atoms) 5

private def state (i : Fin 5) (x : Bool) : State := (i, encodeBit (bit x))

local notation "eval" => Semantics.Erasure.region failure failure raw

private noncomputable def step (env : Env (Sigma Atoms)) (p : State) : Trace (Result ⊕ State) :=
  eval (extend env p.2) (row p.1) >>= pure ∘ splitTransfer 5

private def selected (i : Fin 5) (tag x : Bool) : Result ⊕ State :=
  match original.branch i tag with
  | .goto j => .inr (state j x)
  | .exit => .inl (if x then 1 else 0, .unit)

private theorem run_step (env : Env (Sigma Atoms)) (i : Fin 5) (x : Bool) :
    step env (state i x) =
      (request (original.label i) (bit x) >>= fun
        | .inl b => pure (selected i false (queryBit b))
        | .inr b => pure (selected i true (queryBit b))) := by
  simp only [step, state, row]
  rw [eval_request_case, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with b | b <;> rcases b with u | u <;> cases u <;> fin_cases i <;>
    dsimp [leaf, original] <;>
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, encodeBit,
      Silmaril.Isotope.Semantics.encodeValue, pure_bind, Function.comp_apply] <;> rfl

private theorem step_mem (env : Env (Sigma Atoms)) (i : Fin 5) (x tag pl : Bool) :
    (Silmaril.Elgot.ExceptT.distribute (ε := Bool) (.ok (selected i tag pl)),
      FreeMonoid.of (event (original.label i) x (tag, pl))) ∈
      (Silmaril.Elgot.ExceptT.body (step env) (state i x)).outcomes := by
  rw [Silmaril.Elgot.ExceptT.body, Finite.outcomes_bind_pure]
  refine ⟨(.ok (selected i tag pl), FreeMonoid.of (event (original.label i) x (tag, pl))), ?_, rfl⟩
  change (.ok (selected i tag pl), _) ∈ (step env (state i x)).outcomes
  rw [run_step, Paper.WithCaseBind.BitQuery.Execution.bind_request]
  refine ⟨(tag, pl), 1, ?_, mul_one _⟩
  cases tag <;> cases pl <;> exact Set.mem_singleton _

theorem cycle_mem_proof (out : Bool) :
    (.ok ((if out then 1 else 0), .unit), cycleWord out) ∈ (observe before false).outcomes := by
  let env := extend (fun _ => .unit) (encodeBit (bit false))
  have run : observe before false = iter (step env) (state 0 false) := by
    unfold observe
    rw [original_shape, Semantics.Erasure.region]
    simp only [Semantics.Erasure.region, Semantics.Erasure.term, pure_bind]
    rfl
  rw [run]
  exact (Tagged.mem_iter _ _ _ _).2
    (.more (step_mem env 0 false false true) (.more (step_mem env 1 true false false)
      (.more (step_mem env 3 false false true) (.more (step_mem env 2 true false false)
        (.more (step_mem env 4 false true true) (.more (step_mem env 0 true false false)
          (.done (step_mem env 1 false true out))))))))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers.Example
