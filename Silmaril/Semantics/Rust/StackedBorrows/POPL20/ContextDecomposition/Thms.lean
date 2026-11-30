module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

/-- Frozen Iris [`fill_app`](https://gitlab.mpi-sws.org/iris/iris/blob/aa7871c78035e3b23650f40291096293b5a4b50b/theories/program_logic/ectxi_language.v#L92-95).
The inner frames come first in the list. -/
theorem Context.plug_append (inner outer : Context) (hole : Expr) :
    Context.plug (inner ++ outer) hole = outer.plug (inner.plug hole) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.plug_append inner outer hole

/-- The frozen [`fill_result`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L372-379)
with the result identified. -/
theorem Context.plug_toResult_eq_some_iff (ctx : Context) (hole : Expr) {result : Result} :
    (ctx.plug hole).toResult = some result ↔ ctx = [] ∧ hole.toResult = some result :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.plug_toResult ctx hole

/-- Frozen [`head_ctx_step_result`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L346-354).
A head step at a filled frame requires a value or place in that frame's hole. -/
theorem HeadStep.plug_hole_result {fns : FunctionEnv} {before after : State}
    {item : ContextItem} {hole result : Expr} {event : ExprEvent}
    (step : HeadStep fns before (item.plug hole) event after result) :
    ∃ r, hole.toResult = some r :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_hole_result step

/-- Frozen Iris [`step_by_val`](https://gitlab.mpi-sws.org/iris/iris/blob/aa7871c78035e3b23650f40291096293b5a4b50b/theories/program_logic/ectx_language.v#L93-98)
with the focused filling identified. The requested context is a suffix of the
actual head step's context. -/
theorem Context.step_by_val {fns : FunctionEnv} {before after : State} {redex result hole : Expr}
    {event : ExprEvent} {actual outer : Context}
    (eq : outer.plug hole = actual.plug redex) (nonresult : hole.toResult = none)
    (head : HeadStep fns before redex event after result) :
    ∃ inner : Context, actual = inner ++ outer ∧ hole = inner.plug redex :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.step_by_val eq nonresult head

/-- Frozen Iris [`fill_step_inv`](https://gitlab.mpi-sws.org/iris/iris/blob/aa7871c78035e3b23650f40291096293b5a4b50b/theories/program_logic/language.v#L52-55)
for lists of POPL20 frames. The focused step retains the same states, observations
and spawns. -/
theorem PrimStep.fill_step_inv {fns : FunctionEnv} {ctx : Context} {hole dst : Expr}
    {before after : State} {events : List ExprEvent} {spawned : List Expr}
    (nonresult : hole.toResult = none)
    (step : PrimStep fns (ctx.plug hole) before events dst after spawned) :
    ∃ hole', dst = ctx.plug hole' ∧ PrimStep fns hole before events hole' after spawned :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.fill_step_inv nonresult step

theorem PrimStep.fill {fns : FunctionEnv} {src dst : Expr} {before after : State}
    {events : List ExprEvent} {spawned : List Expr} (ctx : Context)
    (step : PrimStep fns src before events dst after spawned) :
    PrimStep fns (ctx.plug src) before events (ctx.plug dst) after spawned :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.prim_fill ctx step

/-- Frozen [`fill_tstep_inv`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_inversion.v#L78-89).
A thread step from a non-result hole refills the same context. -/
theorem ThreadStep.fill_tstep_inv {fns : FunctionEnv} {ctx : Context} {hole dst : Expr}
    {before after : State} (nonresult : hole.toResult = none)
    (step : ThreadStep fns (ctx.plug hole, before) (dst, after)) :
    ∃ hole', dst = ctx.plug hole' ∧ ThreadStep fns (hole, before) (hole', after) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.fill_tstep_inv nonresult step

/-- Frozen [`fill_step_inv_2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local_adequacy.v#L10-17).
A step out of a filled context either steps in the hole, or the hole already
holds a result. -/
theorem ThreadStep.fill_step_inv_2 {fns : FunctionEnv} {ctx : Context} {hole dst : Expr}
    {before after : State} (step : ThreadStep fns (ctx.plug hole, before) (dst, after)) :
    (∃ hole', dst = ctx.plug hole' ∧ ThreadStep fns (hole, before) (hole', after)) ∨
      (∃ result, hole.toResult = some result) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.fill_step_inv_2 step

/-- Frozen [`fill_tstep_once`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_inversion.v#L53-55). -/
theorem ThreadStep.fill {fns : FunctionEnv} {src dst : ThreadConfig} (ctx : Context)
    (step : ThreadStep fns src dst) :
    ThreadStep fns (ctx.plug src.1, src.2) (ctx.plug dst.1, dst.2) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_fill ctx step

/-- Frozen [`fill_tstep_rtc`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_inversion.v#L57-65). -/
theorem ThreadStep.RTC.fill {fns : FunctionEnv} {src dst : ThreadConfig} (ctx : Context)
    (steps : ThreadStep.RTC fns src dst) :
    ThreadStep.RTC fns (ctx.plug src.1, src.2) (ctx.plug dst.1, dst.2) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.rtc_fill ctx steps

/-- Frozen [`fill_tstep_tc`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_inversion.v#L67-76). -/
theorem ThreadStep.TC.fill {fns : FunctionEnv} {src dst : ThreadConfig} (ctx : Context)
    (steps : ThreadStep.TC fns src dst) :
    ThreadStep.TC fns (ctx.plug src.1, src.2) (ctx.plug dst.1, dst.2) :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.tc_fill ctx steps

/-- Frozen [`result_tstep_stuck`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_inversion.v#L100-102).
A bare value or place has no thread step. -/
theorem ThreadStep.toResult_eq_none {fns : FunctionEnv} {src dst : ThreadConfig}
    (step : ThreadStep fns src dst) : src.1.toResult = none :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.thread_not_result step

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
