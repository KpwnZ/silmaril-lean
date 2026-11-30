module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Defs
import Mathlib.Data.List.Induction
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy

open Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem neverStuck_fill_inv {fns : FunctionEnv} {ctx : Context} {src : ThreadConfig}
    (safe : NeverStuck fns (ctx.plug src.1, src.2)) : NeverStuck fns src := by
  rintro ⟨next, state⟩ steps
  cases result : next.toResult with
  | some r => exact .inl ⟨r, result⟩
  | none =>
    rcases safe _ (steps.fill ctx) with ⟨r, ret⟩ | ⟨⟨dst, after⟩, step⟩
    · have eq := ((Context.plug_toResult_eq_some_iff ctx next).mp ret).2
      rw [result] at eq
      contradiction
    · obtain ⟨hole, _, focus⟩ := ThreadStep.fill_tstep_inv result step
      exact .inr ⟨(hole, after), focus⟩

private theorem plug_nonresult {ctx : Context} {e : Expr} (nonresult : e.toResult = none) :
    (ctx.plug e).toResult = none := by
  cases eq : (ctx.plug e).toResult with
  | none => rfl
  | some r =>
    have h := ((Context.plug_toResult_eq_some_iff ctx e).mp eq).2
    rw [nonresult] at h
    contradiction

private theorem result_nonstep {r : Result} {e : Expr} (ret : e = r.toExpr)
    (nonresult : e.toResult = none) : False := by
  have h := Expr.toResult_eq_some_iff.mpr ret
  rw [nonresult] at h
  contradiction

/-- A fully evaluated call can only step at the head. A place in the argument
list is an evaluated operand, but cannot satisfy the head rule's value premise. -/
theorem call_inv {fns : FunctionEnv} {name : String} {args : List Result}
    {before : State} {next : ThreadConfig}
    (step : ThreadStep fns (.call (.value [.fnPtr name]) (args.map Result.toExpr), before) next) :
    ∃ fn values body, fns[name]? = some fn ∧
      args.map Result.toExpr = values.map Expr.value ∧
      Expr.substArgs fn.binders values fn.body = some body ∧
      next = (.endCall (.initCall body), before) := by
  rcases next with ⟨dst, after⟩
  cases step with
  | step prim =>
    generalize h : Expr.call (.value [.fnPtr name]) (args.map Result.toExpr) = e at prim
    cases prim with
    | @context ctx redex out _ _ _ head =>
      cases ctx using List.reverseRecOn with
      | nil =>
        simp only [Context.plug] at h ⊢
        cases head with
        | pure p =>
          cases p <;> simp at h
          case call lookup subst =>
            obtain ⟨rfl, argsEq⟩ := h
            exact ⟨_, _, _, lookup, argsEq, subst, rfl⟩
        | memory m => cases m <;> simp [HeadExpr.toExpr] at h
      | append_singleton ctx item =>
        rw [Context.plug_append] at h
        have none := plug_nonresult (ctx := ctx) head.toResult_eq_none
        cases item <;> simp [Context.plug, ContextItem.plug] at h
        · exact (result_nonstep (r := .value [.fnPtr name]) h.1.symm none).elim
        · obtain ⟨_, argsEq⟩ := h
          have mem : Context.plug ctx redex ∈ args.map Result.toExpr := by
            rw [argsEq]
            simp
          obtain ⟨arg, _, eq⟩ := List.mem_map.mp mem
          exact (result_nonstep eq.symm none).elim

private theorem result_eq_value {r : Result} {v : Value}
    (eq : r.toExpr = .value v) : r = .value v := by
  cases r with
  | value _ => simpa [Result.toExpr] using eq
  | place => cases eq

theorem call_values {r : Res} {argsS argsT : List Result} {valuesS valuesT : List Value}
    (related : List.Forall₂ (Res.ResultRel r) argsS argsT)
    (src : argsS.map Result.toExpr = valuesS.map Expr.value)
    (tgt : argsT.map Result.toExpr = valuesT.map Expr.value) :
    List.Forall₂ (Res.ValueRel r) valuesS valuesT := by
  induction related generalizing valuesS valuesT with
  | nil => cases valuesS <;> cases valuesT <;> simp_all [List.Forall₂.nil]
  | @cons rs rt _ _ rel _ ih =>
    cases valuesS with
    | nil => simp at src
    | cons vs valuesS =>
      cases valuesT with
      | nil => simp at tgt
      | cons vt valuesT =>
        have ⟨eqS, restS⟩ := List.cons.inj src
        have ⟨eqT, restT⟩ := List.cons.inj tgt
        have rsValue := result_eq_value eqS
        have rtValue := result_eq_value eqT
        subst rs
        subst rt
        exact .cons rel (ih restS restT)

/-- Frozen `tstep_end_call_inv` at an already evaluated result, including the
value restriction and the precise state change at the top of the stack. -/
theorem endCall_inv {fns : FunctionEnv} {result : Result}
    {before : State} {next : ThreadConfig}
    (step : ThreadStep fns (.endCall result.toExpr, before) next) :
    ∃ value call rest, result = .value value ∧ before.calls = call :: rest ∧
      next = (.value value, { before with calls := rest }) := by
  rcases next with ⟨dst, after⟩
  cases step with
  | step prim =>
    generalize h : Expr.endCall result.toExpr = e at prim
    cases prim with
    | @context ctx redex out _ _ _ head =>
      cases ctx using List.reverseRecOn with
      | nil =>
        simp only [Context.plug] at h ⊢
        cases head with
        | pure p => cases p <;> simp at h
        | memory m =>
          cases m <;> simp [HeadExpr.toExpr] at h
          case endCall lifecycle =>
            have eq := result_eq_value h
            cases lifecycle with
            | endCall _ _ rest top => exact ⟨_, _, rest, eq, top, rfl⟩
      | append_singleton ctx item =>
        rw [Context.plug_append] at h
        have none := plug_nonresult (ctx := ctx) head.toResult_eq_none
        cases item <;> simp [Context.plug, ContextItem.plug] at h
        exact (result_nonstep h.symm none).elim

theorem endCall_step {fns : FunctionEnv} {value : Value} {before : State}
    {call : CallId} {rest : ActiveCalls} (top : before.calls = call :: rest) :
    ThreadStep fns (.endCall (.value value), before) (.value value, { before with calls := rest }) :=
  .step (.context [] (.memory (.endCall (.endCall call value rest top))))

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy
