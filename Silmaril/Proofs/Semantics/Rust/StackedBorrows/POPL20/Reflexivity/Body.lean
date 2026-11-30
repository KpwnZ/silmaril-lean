module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Memory
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Steps
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Syntax
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Resources

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA Iris.Algebra
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem token_extend {r extra : Res} {c : CallId}
    (valid : ✓ (r • extra)) (token : Res.EndCallSat r c) : Res.EndCallSat (r • extra) c :=
  Res.call_lookup_op_left valid token

private theorem ordinary {frame r : Res} {fs ft : FunctionEnv} {s t t' : State} {e e' : Expr}
    (notCall : ¬ ∃ (k : Context) (name : String) (args : List Value),
      e = k.plug (.call (.value [.fnPtr name]) (args.map Expr.value)))
    (wellFormed : PublicExpr r e) (world : Res.Wsat (frame • r) s t)
    (step : ThreadStep ft (e, t) (e', t')) :
    ∃ extra s', ThreadStep fs (e, s) (e', s') ∧
      Res.Wsat (frame • (r • extra)) s' t' ∧ PublicExpr (r • extra) e' ∧ t'.calls = t.calls := by
  obtain ⟨k, redex, event, result, eq, rfl, head⟩ := unfill step
  subst e
  cases head with
  | @pure _ event _ step =>
    cases event with
    | silent =>
      obtain ⟨ready, replug⟩ := context_public (k := k) (r' := r) (e' := result)
        (fun _ h => h) wellFormed
      have source := pure_silent (fun loc => (heap_domain world loc).symm) (ft := fs) step
      refine ⟨unit, _, (head_thread (.pure source)).fill k, ?_⟩
      rw [unit_right_id_L]
      exact ⟨world, replug (pure_public step ready), rfl⟩
    | newCall name =>
      cases step with
      | call => exact (notCall ⟨k, name, _, rfl⟩).elim
  | @memory redex result event after headStep =>
    have ready := (context_public (k := k) (r' := r) (e' := redex.toExpr)
      (fun _ h => h) wellFormed).1
    obtain ⟨extra, s', event', source, world', related, calls⟩ := memory_match ready world headStep
    have replug := (context_public (k := k) (e' := result.toExpr) (fun _ =>
      expr_mono (valid_local world'.valid)) wellFormed).2
    exact ⟨extra, s', (head_thread (.memory source)).fill k, world', replug related, calls⟩

private theorem values_related {r : Res} {values : List Value}
    (ok : PublicExprs r (values.map Expr.value)) :
    List.Forall₂ (Res.ValueRel r) values values := by
  induction values with
  | nil => exact .nil
  | cons v rest ih => exact .cons ok.1 (ih ok.2)

private theorem args_results {r : Res} {vs : List Value}
    (related : List.Forall₂ (Res.ValueRel r) vs vs) :
    List.Forall₂ (Res.ResultRel r) (vs.map Result.value) (vs.map Result.value) := by
  induction vs with
  | nil => exact .nil
  | cons v rest ih =>
    cases related with
    | cons h tl => exact .cons h (ih tl)

private theorem init_context {k : Context} {e body : Expr}
    (eq : k.plug e = .initCall body) : k = [] ∧ e = .initCall body := by
  induction k generalizing e with
  | nil => exact ⟨rfl, eq⟩
  | cons item rest ih =>
    have h := (ih (e := item.plug e) eq).2
    cases item <;> contradiction

private theorem init_head {fns : FunctionEnv} {redex e e' : Expr} {t t' : State}
    {event : ExprEvent} (head : HeadStep fns t redex event t' e')
    (eq : redex = .initCall e) : e' = e ∧ t' = t.initCall.2 := by
  cases head with
  | pure step => cases step <;> contradiction
  | memory step =>
    cases step with
    | initCall body step =>
      cases eq
      cases step
      exact ⟨rfl, rfl⟩
    | _ => contradiction

private theorem init_step {fns : FunctionEnv} {e e' : Expr} {t t' : State}
    (step : ThreadStep fns (.initCall e, t) (e', t')) : e' = e ∧ t' = t.initCall.2 := by
  obtain ⟨k, redex, _, result, eq, dst, head⟩ := unfill step
  obtain ⟨rfl, focused⟩ := init_context eq.symm
  change e' = result at dst
  subst result
  exact init_head head focused

private def BodyRelation (calls : ActiveCalls) (r : Res) (_ : Nat) (s t : ThreadConfig) : Prop :=
  s.1 = t.1 ∧
    ((∃ e, t.1 = .initCall e ∧ PublicExpr r e ∧ t.2.calls = calls) ∨
      (PublicExpr r t.1 ∧ ∃ c, t.2.calls = c :: calls ∧ Res.EndCallSat r c))

private theorem body {fs ft : FunctionEnv} {calls : ActiveCalls} {r : Res} {idx : Nat}
    {s t : ThreadConfig} (lookups : SimLocalFunsLookup fs ft)
    (rel : BodyRelation calls r idx s t) : LocalBody fs ft (FunctionPost calls) r idx s t := by
  classical
  refine LocalBody.coinduct fs ft (FunctionPost calls) (BodyRelation calls) ?_ r idx s t rel
  rintro own n ⟨es, src⟩ ⟨et, tgt⟩ ⟨same, entry | running⟩ safe frame world
  change es = et at same
  all_goals dsimp only at *
  all_goals rw [same] at safe ⊢
  · obtain ⟨e, eq, ready, stack⟩ := entry
    rw [eq] at safe ⊢
    refine ⟨body_progress lookups world safe, ?_, .inl ?_⟩
    · intro result ret
      contradiction
    · rintro ⟨e', next⟩ step
      obtain ⟨dstEq, stateEq⟩ := init_step step
      subst e' next
      let token := Res.callToken tgt.nextCall ∅
      have w := Res.wsat_initCall world
      rw [← assoc'] at w
      have ownCall : Res.EndCallSat token tgt.nextCall := by
        exact Iris.Std.LawfulPartialMap.get?_singleton_eq rfl
      have source : ThreadStep fs (.initCall e, src) (e, src.initCall.2) :=
        head_thread (.memory (.initCall e .initCall))
      refine ⟨(e, src.initCall.2), own • token, n, .inl (.single source), w, rfl, .inr ?_⟩
      have valid : ✓ (token • own) := by
        rw [comm']
        exact valid_local w.valid
      have keepToken := token_extend valid ownCall
      rw [comm'] at keepToken
      exact ⟨expr_mono (valid_local w.valid) ready,
        tgt.nextCall, congrArg (List.cons tgt.nextCall) stack, keepToken⟩
  · obtain ⟨ready, c, stack, token⟩ := running
    refine ⟨body_progress lookups world safe, ?_, ?_⟩
    · intro rt ret
      have eq := Expr.toResult_eq_some_iff.mp ret
      change et = rt.toExpr at eq
      rw [eq] at ready ⊢
      exact ⟨rt, src, own, .refl, world, ⟨c, stack, token⟩, public_result.mp ready⟩
    · by_cases call : ∃ (k : Context) (name : String) (args : List Value),
          et = k.plug (.call (.value [.fnPtr name]) (args.map Expr.value))
      · obtain ⟨k, name, args, rfl⟩ := call
        right
        let argResults := args.map Result.value
        have mapped : argResults.map Result.toExpr = args.map Expr.value := by
          simp [argResults, List.map_map, Function.comp_def, Result.toExpr]
        have h := (context_public (k := k) (r' := own) (e' := .value [])
          (fun _ h => h) ready).1
        have argRel := values_related h.2
        refine ⟨k, k, name, argResults, argResults, src, own, core own, ?_, ?_, ?_,
          args_results (argRel.imp (fun h => by cases value_eq h; exact value_core h)), ?_⟩
        · rw [mapped]
        · rw [mapped]
        · rw [op_core]
          exact world
        · intro ret vs vt s' t' values w restored
          cases value_eq values
          have valid := valid_local w.valid
          have replug := (context_public (k := k) (e' := Expr.value vs)
            (fun _ => expr_mono valid) ready).2
          have publicValue : PublicExpr (own • ret) (.value vs) := by
            rw [comm']
            apply value_mono (r := ret) (frame := own) ?_ values
            rw [comm']
            exact valid
          exact ⟨n, rfl, .inr ⟨replug publicValue, c, restored.symm.trans stack,
            token_extend valid token⟩⟩
      · left
        rintro ⟨e', next⟩ step
        obtain ⟨extra, src', source, world', ready', stack'⟩ :=
          ordinary (fs := fs) call ready world step
        exact ⟨(e', src'), own • extra, n, .inl (.single source), world', rfl,
          .inr ⟨ready', c, stack'.trans stack, token_extend (valid_local world'.valid) token⟩⟩

theorem mod_fun_refl {fn : FunctionDef} (wf : fn.body.CodeWf) :
    SimModFun fn fn := by
  intro fs ft lookups r es et vs vt src tgt values subS subT
  cases args_eq values
  have eq := Option.some.inj (subS.symm.trans subT)
  subst es
  exact ⟨10, body lookups ⟨rfl, .inl ⟨et, rfl,
    subst_args_public values (public_code wf) subT, rfl⟩⟩⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
