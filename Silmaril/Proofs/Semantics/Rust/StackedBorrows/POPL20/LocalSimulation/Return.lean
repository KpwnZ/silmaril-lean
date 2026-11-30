module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Defs
import Mathlib.Data.List.Induction
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem endCall_head_inv {fns : FunctionEnv} {before after : State} {ret : Result}
    {dst : Expr} {event : ExprEvent}
    (step : HeadStep fns before (.endCall ret.toExpr) event after dst) :
    ∃ v call, ret = .value v ∧ dst = .value v ∧ LifecycleStep before (.endCall call v) after := by
  generalize start : Expr.endCall ret.toExpr = redex at step
  cases step with
  | pure step => cases step <;> cases start
  | memory step =>
    cases step <;> simp only [HeadExpr.toExpr, Expr.endCall.injEq, reduceCtorEq] at start
    case endCall step =>
      cases ret <;> simp [Result.toExpr] at start
      subst_vars
      exact ⟨_, _, rfl, rfl, step⟩

theorem endCall_inv {fns : FunctionEnv} {before after : State} {ret : Result} {dst : Expr}
    (step : ThreadStep fns (.endCall ret.toExpr, before) (dst, after)) :
    ∃ v call, ret = .value v ∧ dst = .value v ∧ LifecycleStep before (.endCall call v) after := by
  cases step with
  | step prim =>
    generalize start : Expr.endCall ret.toExpr = redex at prim
    cases prim with
    | context ctx head =>
      cases ctx using List.reverseRecOn with
      | nil =>
        simp only [Context.plug] at start ⊢
        rw [← start] at head
        exact endCall_head_inv head
      | append_singleton inner item =>
        rw [Context.plug_append] at start
        change Expr.endCall ret.toExpr = item.plug (Context.plug inner _) at start
        cases item <;> simp [ContextItem.plug] at start
        have result : ret.toExpr.toResult = some ret := by cases ret <;> rfl
        rw [start] at result
        have atRedex := ((Context.plug_toResult_eq_some_iff _ _).mp result).2
        rw [head.toResult_eq_none] at atRedex
        contradiction

private theorem endCall_step {fns : FunctionEnv} {before after : State} {call : CallId} {v : Value}
    (step : LifecycleStep before (.endCall call v) after) :
    ThreadStep fns (.endCall (.value v), before) (.value v, after) :=
  .step (PrimStep.context [] (HeadStep.memory (MemoryHeadStep.endCall step)))

theorem endCall_tstep_src_tgt {fs ft : FunctionEnv} {frame r : Res} {src tgt src' : State}
    {rs rt : Result} {es : Expr} (rel : Res.ResultRel r rs rt)
    (world : Res.Wsat (frame • r) src tgt)
    (source : ThreadStep fs (.endCall rs.toExpr, src) (es, src')) :
    ∃ vs vt, rs = .value vs ∧ rt = .value vt ∧ Reducible ft (.endCall rt.toExpr, tgt) := by
  obtain ⟨vs, call, rfl, rfl, step⟩ := endCall_inv source
  have eq := Res.resultRel_eq rel
  subst rt
  cases step with
  | endCall _ _ rest top =>
    exact ⟨vs, vs, rfl, rfl, _, endCall_step
      (.endCall call vs rest (world.stateRel.2.2.1.symm.trans top))⟩

theorem endCall_return {fs ft : FunctionEnv} {frame r : Res} {idx : Nat}
    {callerCalls : ActiveCalls} {rs rt : Result} {src tgt tgt' : State} {et : Expr}
    (post : FunctionPost callerCalls r idx rs src rt tgt)
    (world : Res.Wsat (frame • r) src tgt)
    (target : ThreadStep ft (.endCall rt.toExpr, tgt) (et, tgt')) :
    ∃ call vs vt src', tgt.calls = call :: callerCalls ∧
      ThreadStep fs (.endCall rs.toExpr, src) (.value vs, src') ∧ et = .value vt ∧
      src'.calls = callerCalls ∧ tgt'.calls = callerCalls ∧
      Res.ValueRel (Res.eraseCall r call) vs vt ∧
      Res.Wsat (frame • Res.eraseCall r call) src' tgt' := by
  obtain ⟨⟨call, top, token⟩, rel⟩ := post
  obtain ⟨vt, id, rfl, rfl, step⟩ := endCall_inv target
  cases rs with
  | place => exact False.elim rel
  | value vs =>
    cases step with
    | endCall _ _ rest tgtTop =>
      obtain ⟨idEq, restEq⟩ := List.cons.inj (tgtTop.symm.trans top)
      subst id
      subst rest
      have source := LifecycleStep.endCall call vs callerCalls (world.stateRel.2.2.1.trans top)
      exact ⟨call, vs, vt, _, top, endCall_step source, rfl, rfl, rfl,
        Res.valueRel_eraseCall rel, Res.wsat_endCall world token source
          (LifecycleStep.endCall call vt callerCalls top)⟩

theorem resumeEndCall {fs ft : FunctionEnv} {frame contextRes r : Res} {idx : Nat}
    {outerCalls callerCalls : ActiveCalls} {ks kt : Context}
    {rs rt : Result} {src tgt tgt' : State} {et : Expr}
    (post : FunctionPost callerCalls r idx rs src rt tgt)
    (world : Res.Wsat ((frame • contextRes) • r) src tgt)
    (target : ThreadStep ft (.endCall rt.toExpr, tgt) (et, tgt'))
    (continuation : ∀ r' vs vt src' tgt', Res.Wsat (frame • (contextRes • r')) src' tgt' →
      Res.ValueRel r' vs vt → tgt'.calls = callerCalls →
      ∃ idx', LocalBody fs ft (FunctionPost outerCalls) (contextRes • r') idx'
        (ks.plug (.value vs), src') (kt.plug (.value vt), tgt')) :
    ∃ call vs vt src' idx', tgt.calls = call :: callerCalls ∧
      ThreadStep fs (.endCall rs.toExpr, src) (.value vs, src') ∧ et = .value vt ∧
      src'.calls = callerCalls ∧ tgt'.calls = callerCalls ∧
      Res.Wsat (frame • (contextRes • Res.eraseCall r call)) src' tgt' ∧
      LocalBody fs ft (FunctionPost outerCalls) (contextRes • Res.eraseCall r call) idx'
        (ks.plug (.value vs), src') (kt.plug (.value vt), tgt') := by
  obtain ⟨call, vs, vt, src', top, source, result, stackS, stackT, rel, world'⟩ :=
    endCall_return (fs := fs) post world target
  have resumedWorld : Res.Wsat (frame • (contextRes • Res.eraseCall r call)) src' tgt' := by
    simpa only [assoc] using world'
  obtain ⟨idx', body⟩ := continuation _ _ _ _ _ resumedWorld rel stackT
  exact ⟨call, vs, vt, src', idx', top, source, result, stackS, stackT, resumedWorld, body⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
