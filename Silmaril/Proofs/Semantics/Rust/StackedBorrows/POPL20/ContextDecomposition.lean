module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Defs
import Mathlib.Data.List.Induction
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

private theorem result_roundTrip (result : Result) :
    result.toExpr.toResult = some result := by
  cases result <;> rfl

private theorem result_expr_inj {left right : Result} :
    left.toExpr = right.toExpr ↔ left = right :=
  ⟨fun eq => Option.some.inj (by simpa only [result_roundTrip] using congrArg Expr.toResult eq),
    congrArg Result.toExpr⟩

private theorem item_not_result (item : ContextItem) (hole : Expr) :
    (item.plug hole).toResult = none := by
  cases item <;> rfl

theorem plug_append (inner outer : Context) (hole : Expr) :
    Context.plug (inner ++ outer) hole = outer.plug (inner.plug hole) := by
  induction inner generalizing hole with
  | nil => rfl
  | cons item rest ih => exact ih (item.plug hole)

theorem plug_toResult (ctx : Context) (hole : Expr) {result : Result} :
    (ctx.plug hole).toResult = some result ↔ ctx = [] ∧ hole.toResult = some result := by
  induction ctx generalizing hole with
  | nil => simp [Context.plug]
  | cons item rest ih => simp [Context.plug, ih, item_not_result]

private theorem plug_not_result (ctx : Context) (hole : Expr) (nonresult : hole.toResult = none) :
    (ctx.plug hole).toResult = none := by
  induction ctx generalizing hole with
  | nil => exact nonresult
  | cons item rest ih => exact ih (item.plug hole) (item_not_result item hole)

/-- A non-result marks the first argument after the prefix of results. -/
private theorem call_args_eq {left right : Expr} (leftNone : left.toResult = none)
    (rightNone : right.toResult = none) (xs ys : List Result) {suffix suffix' : List Expr}
    (eq : xs.map Result.toExpr ++ left :: suffix =
      ys.map Result.toExpr ++ right :: suffix') :
    xs = ys ∧ left = right ∧ suffix = suffix' := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using eq
    | cons y ys =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at eq
      simp [eq.1, result_roundTrip] at leftNone
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at eq
      simp [← eq.1, result_roundTrip] at rightNone
    | cons y ys =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
      obtain ⟨prefixEq, holeEq, suffixEq⟩ := ih ys eq.2
      exact ⟨by rw [result_expr_inj.mp eq.1, prefixEq], holeEq, suffixEq⟩

private theorem item_cancel {left right : ContextItem} {e e' : Expr}
    (leftNone : e.toResult = none) (rightNone : e'.toResult = none)
    (eq : left.plug e = right.plug e') : left = right ∧ e = e' := by
  cases left <;> cases right <;> simp [ContextItem.plug, result_expr_inj] at eq
  case callR.callR =>
    obtain ⟨calleeEq, argsEq⟩ := eq
    obtain ⟨prefixEq, holeEq, suffixEq⟩ := call_args_eq leftNone rightNone _ _ argsEq
    exact ⟨by rw [calleeEq, prefixEq, suffixEq], holeEq⟩
  case binOpR.binOpL =>
    rw [← eq.2.1, result_roundTrip] at rightNone
    cases rightNone
  all_goals
    obtain ⟨⟩ := eq
    try subst e'
    simp_all [result_roundTrip]

private theorem call_arg_result {hole : Expr} {evaluated : List Result} {remaining : List Expr}
    {values : List Value}
    (eq : evaluated.map Result.toExpr ++ hole :: remaining = values.map Expr.value) :
    ∃ r, hole.toResult = some r := by
  have mem : hole ∈ values.map Expr.value := by
    rw [← eq]
    simp
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨.value v, rfl⟩

/-- Invert the actual head rule. In a right call frame the selected argument
must belong to the head rule's list of value arguments. -/
theorem head_hole_result {fns : FunctionEnv} {before after : State}
    {item : ContextItem} {hole result : Expr} {event : ExprEvent}
    (step : HeadStep fns before (item.plug hole) event after result) :
    ∃ r, hole.toResult = some r := by
  generalize eq : item.plug hole = redex at step
  cases step with
  | pure step =>
    cases step <;> cases item <;> simp [ContextItem.plug] at eq
    case call.callR => exact call_arg_result eq.2
    case letE.letRhs => rw [eq.2.1]; exact ⟨_, result_roundTrip _⟩
    all_goals
      obtain ⟨⟩ := eq
      simp_all [Expr.toResult]
  | memory step =>
    cases step <;> cases item <;> simp [ContextItem.plug, HeadExpr.toExpr] at eq
    all_goals
      obtain ⟨⟩ := eq
      simp_all [Expr.toResult]

/-- Cancel common outer frames. If the actual context runs out first, a head
step would have to occur above a non-result hole. -/
theorem step_by_val {fns : FunctionEnv} {before after : State} {redex result hole : Expr}
    {event : ExprEvent} {actual outer : Context}
    (eq : outer.plug hole = actual.plug redex) (nonresult : hole.toResult = none)
    (head : HeadStep fns before redex event after result) :
    ∃ inner : Context, actual = inner ++ outer ∧ hole = inner.plug redex := by
  induction outer using List.reverseRecOn generalizing actual with
  | nil => exact ⟨actual, by simp, eq⟩
  | append_singleton rest item ih =>
    cases actual using List.reverseRecOn with
    | nil =>
      rw [plug_append] at eq
      change item.plug (Context.plug rest hole) = redex at eq
      rw [← eq] at head
      obtain ⟨r, hr⟩ := head_hole_result head
      rw [plug_not_result rest hole nonresult] at hr
      cases hr
    | append_singleton actualRest actualItem =>
      rw [plug_append, plug_append] at eq
      change
        item.plug (Context.plug rest hole) = actualItem.plug (Context.plug actualRest redex) at eq
      have ⟨frameEq, innerEq⟩ :=
        item_cancel (plug_not_result actualRest redex head.toResult_eq_none)
          (plug_not_result rest hole nonresult) eq.symm
      obtain ⟨inner, actualEq, holeEq⟩ := ih innerEq.symm
      exact ⟨inner, by rw [actualEq, frameEq, List.append_assoc], holeEq⟩

theorem fill_step_inv {fns : FunctionEnv} {ctx : Context} {hole dst : Expr}
    {before after : State} {events : List ExprEvent} {spawned : List Expr}
    (nonresult : hole.toResult = none)
    (step : PrimStep fns (ctx.plug hole) before events dst after spawned) :
    ∃ hole', dst = ctx.plug hole' ∧ PrimStep fns hole before events hole' after spawned := by
  generalize eq : ctx.plug hole = src at step
  cases step with
  | context actual head =>
    obtain ⟨inner, rfl, holeEq⟩ := step_by_val eq nonresult head
    exact ⟨_, plug_append inner ctx _, holeEq ▸ PrimStep.context inner head⟩

theorem prim_fill {fns : FunctionEnv} {src dst : Expr} {before after : State}
    {events : List ExprEvent} {spawned : List Expr} (ctx : Context)
    (step : PrimStep fns src before events dst after spawned) :
    PrimStep fns (ctx.plug src) before events (ctx.plug dst) after spawned := by
  cases step with
  | context inner head =>
    simpa only [plug_append] using PrimStep.context (inner ++ ctx) head

theorem fill_tstep_inv {fns : FunctionEnv} {ctx : Context} {hole dst : Expr}
    {before after : State} (nonresult : hole.toResult = none)
    (step : ThreadStep fns (ctx.plug hole, before) (dst, after)) :
    ∃ hole', dst = ctx.plug hole' ∧ ThreadStep fns (hole, before) (hole', after) := by
  cases step with
  | step prim =>
    obtain ⟨hole', eq, focused⟩ := fill_step_inv nonresult prim
    exact ⟨hole', eq, .step focused⟩

theorem fill_step_inv_2 {fns : FunctionEnv} {ctx : Context} {hole dst : Expr}
    {before after : State} (step : ThreadStep fns (ctx.plug hole, before) (dst, after)) :
    (∃ hole', dst = ctx.plug hole' ∧ ThreadStep fns (hole, before) (hole', after)) ∨
      (∃ result, hole.toResult = some result) := by
  cases eq : hole.toResult with
  | none => exact .inl (fill_tstep_inv eq step)
  | some result => exact .inr ⟨result, rfl⟩

theorem thread_fill {fns : FunctionEnv} {src dst : ThreadConfig} (ctx : Context)
    (step : ThreadStep fns src dst) :
    ThreadStep fns (ctx.plug src.1, src.2) (ctx.plug dst.1, dst.2) := by
  cases step with
  | step prim => exact .step (prim_fill ctx prim)

theorem rtc_fill {fns : FunctionEnv} {src dst : ThreadConfig} (ctx : Context)
    (steps : ThreadStep.RTC fns src dst) :
    ThreadStep.RTC fns (ctx.plug src.1, src.2) (ctx.plug dst.1, dst.2) := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (thread_fill ctx step)

theorem tc_fill {fns : FunctionEnv} {src dst : ThreadConfig} (ctx : Context)
    (steps : ThreadStep.TC fns src dst) :
    ThreadStep.TC fns (ctx.plug src.1, src.2) (ctx.plug dst.1, dst.2) := by
  induction steps with
  | single step => exact .single (thread_fill ctx step)
  | tail _ step ih => exact ih.tail (thread_fill ctx step)

theorem thread_not_result {fns : FunctionEnv} {src dst : ThreadConfig}
    (step : ThreadStep fns src dst) : src.1.toResult = none := by
  obtain ⟨src, before⟩ := src
  obtain ⟨dst, after⟩ := dst
  cases step with
  | step prim =>
    cases prim with
    | context ctx head => exact plug_not_result ctx _ head.toResult_eq_none

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
