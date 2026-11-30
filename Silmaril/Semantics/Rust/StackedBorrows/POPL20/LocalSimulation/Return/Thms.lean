module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Return

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

/-- Frozen [`tstep_end_call_inv`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_inversion.v#L698-713).
An evaluated `EndCall` can step only on a value, by the lifecycle pop. -/
theorem ThreadStep.endCall_inv {fns : FunctionEnv} {before after : State} {ret : Result} {dst : Expr}
    (step : ThreadStep fns (.endCall ret.toExpr, before) (dst, after)) :
    ∃ v call, ret = .value v ∧ dst = .value v ∧ LifecycleStep before (.endCall call v) after :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.endCall_inv step

/-- Frozen [`end_call_tstep_src_tgt`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L2063-2080).
Source progress at an evaluated return gives target progress before any token is consumed. -/
theorem endCall_tstep_src_tgt {fs ft : FunctionEnv} {frame r : Res} {src tgt src' : State}
    {rs rt : Result} {es : Expr} (rel : Res.ResultRel r rs rt)
    (world : Res.Wsat (frame • r) src tgt)
    (source : ThreadStep fs (.endCall rs.toExpr, src) (es, src')) :
    ∃ vs vt, rs = .value vs ∧ rt = .value vt ∧ Reducible ft (.endCall rt.toExpr, tgt) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.endCall_tstep_src_tgt rel world source

/-- The synchronized return calculation used by frozen
[`sim_body_end_call` and `sim_body_end_call_elim'`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl_mem_step.v#L2082-2170). -/
theorem endCall_return {fs ft : FunctionEnv} {frame r : Res} {idx : Nat}
    {callerCalls : ActiveCalls} {rs rt : Result} {src tgt tgt' : State} {et : Expr}
    (post : FunctionPost callerCalls r idx rs src rt tgt)
    (world : Res.Wsat (frame • r) src tgt)
    (target : ThreadStep ft (.endCall rt.toExpr, tgt) (et, tgt')) :
    ∃ call vs vt src', tgt.calls = call :: callerCalls ∧
      ThreadStep fs (.endCall rs.toExpr, src) (.value vs, src') ∧ et = .value vt ∧
      src'.calls = callerCalls ∧ tgt'.calls = callerCalls ∧
      Res.ValueRel (Res.eraseCall r call) vs vt ∧
      Res.Wsat (frame • Res.eraseCall r call) src' tgt' :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.endCall_return post world target

/-- The nested frame's `CONTINUATION` premises in frozen
[`sim_local_frames_cons`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local_adequacy.v#L39-63)
are supplied after the paired pop. The resumed body uses the caller's contexts and the
outer frame's saved stack in its postcondition. -/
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
        (ks.plug (.value vs), src') (kt.plug (.value vt), tgt') :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.resumeEndCall post world target continuation

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
