module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ContextDecomposition.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy.Steps

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA Iris.Algebra
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem safe_after {fs : FunctionEnv} {src next : ThreadConfig}
    (safe : NeverStuck fs src) (path : ThreadStep.RTC fs src next) :
    NeverStuck fs next :=
  fun stop rest => safe stop (path.trans rest)

private theorem terminal_or_step {fs : FunctionEnv} {src : ThreadConfig}
    (safe : NeverStuck fs src) (nonresult : src.1.toResult = none) : Reducible fs src := by
  rcases safe src .refl with ⟨r, ret⟩ | red
  · change src.1.toResult = some r at ret
    rw [nonresult] at ret
    contradiction
  · exact red

private theorem endCall_value_of_safe {fs : FunctionEnv} {ctx : Context} {s : State} {rs : Result}
    (safe : NeverStuck fs (ctx.plug (.endCall rs.toExpr), s)) :
    ∃ vs, rs = .value vs := by
  have focused := neverStuck_fill_inv (ctx := ctx) (src := (.endCall rs.toExpr, s)) safe
  obtain ⟨next, step⟩ := terminal_or_step focused rfl
  obtain ⟨vs, _, _, value, _, _⟩ := endCall_inv step
  exact ⟨vs, value⟩

private def ConfigMatch (fs ft : FunctionEnv) (idx : Nat) (src nextT : ThreadConfig) : Prop :=
  ∃ idx' nextS, (ThreadStep.TC fs src nextS ∨ (idx' < idx ∧ src = nextS)) ∧
    SimLocalConf fs ft idx' nextS nextT

private theorem match_step {fs ft : FunctionEnv} {ambient calls ks kt stack r idx' idx}
    {src nextS nextT : ThreadConfig}
    (frames : SimLocalFrames fs ft ambient calls ks kt stack)
    (progress : ThreadStep.TC fs src nextS ∨ (idx' < idx ∧ nextS = src))
    (world : Res.Wsat (ambient • r) nextS.2 nextT.2)
    (body : LocalBody fs ft (FunctionPost calls) r idx' nextS nextT) :
    ConfigMatch fs ft idx (ks.plug src.1, src.2) (kt.plug nextT.1, nextT.2) :=
  ⟨idx', _, progress.imp (·.fill ks) (fun ⟨lt, eq⟩ => ⟨lt, by rw [eq]⟩),
    .intro frames body world⟩

private theorem match_call {fs ft : FunctionEnv} {ambient calls ks kt stack idx}
    {src : ThreadConfig} {s t : State} {innerS innerT : Context} {name : String}
    {argsS argsT : List Result} {callerRes argsRes : Res} {nextT : ThreadConfig}
    (funs : SimLocalFuns fs ft)
    (frames : SimLocalFrames fs ft ambient calls ks kt stack)
    (safe : NeverStuck fs src)
    (path : ThreadStep.RTC fs src
      (innerS.plug (.call (.value [.fnPtr name]) (argsS.map Result.toExpr)), s))
    (world : Res.Wsat (ambient • (callerRes • argsRes)) s t)
    (related : List.Forall₂ (Res.ResultRel argsRes) argsS argsT)
    (resume : ∀ r' vs vt src' tgt', Res.ValueRel r' vs vt →
      Res.Wsat (ambient • (callerRes • r')) src' tgt' → t.calls = tgt'.calls →
      ∃ idx', LocalBody fs ft (FunctionPost calls) (callerRes • r') idx'
        (innerS.plug (.value vs), src') (innerT.plug (.value vt), tgt'))
    (step : ThreadStep ft (innerT.plug (.call (.value [.fnPtr name]) (argsT.map Result.toExpr)), t)
      nextT) :
    ConfigMatch fs ft idx (ks.plug src.1, src.2) (kt.plug nextT.1, nextT.2) := by
  rcases nextT with ⟨dst, after⟩
  obtain ⟨et, rfl, stepT⟩ := ThreadStep.fill_tstep_inv (ctx := innerT) rfl step
  obtain ⟨fnT, valuesT, bodyT, lookupT, argsEqT, substT, eqT⟩ := call_inv stepT
  cases eqT
  have callSafe := neverStuck_fill_inv (ctx := innerS)
    (src := (.call (.value [.fnPtr name]) (argsS.map Result.toExpr), s)) (safe_after safe path)
  obtain ⟨next, stepS⟩ := terminal_or_step callSafe rfl
  obtain ⟨fnS, valuesS, bodyS, lookupS, argsEqS, substS, eqS⟩ := call_inv stepS
  subst next
  obtain ⟨fnT', lookupT', _, sim⟩ := funs name fnS lookupS
  have eq := Option.some.inj (lookupT'.symm.trans lookupT)
  subst fnT'
  obtain ⟨idx', body⟩ := sim argsRes bodyS bodyT valuesS valuesT s t
    (call_values related argsEqS argsEqT) substS substT
  have progress := ThreadStep.TC.fill ks (Relation.TransGen.tail' path (stepS.fill innerS))
  let frame : LocalFrame := ⟨callerRes, t.calls, innerS, innerT⟩
  have frames' : SimLocalFrames fs ft (ambient • callerRes) t.calls
      (.endCall :: innerS ++ ks) (.endCall :: innerT ++ kt) (frame :: stack) :=
    .cons frame frames (fun r vs vt src' tgt' ret w restored =>
      resume r vs vt src' tgt' ret w restored.symm)
  rw [assoc'] at world
  have conf := SimLocalConf.intro frames' body world
  change SimLocalConf fs ft idx'
    ((innerS ++ ks).plug (.endCall (.initCall bodyS)), s)
    ((innerT ++ kt).plug (.endCall (.initCall bodyT)), t) at conf
  rw [Context.plug_append, Context.plug_append] at conf
  exact ⟨idx', _, .inl progress, conf⟩

private theorem match_return {fs ft : FunctionEnv} {ambient calls ks kt stack idx}
    {src nextT : ThreadConfig} {t srcRet : State} {r : Res} {rs rt : Result}
    (update : EndCallWorldUpdate)
    (frames : SimLocalFrames fs ft ambient calls ks kt stack)
    (safe : NeverStuck fs (ks.plug src.1, src.2))
    (path : ThreadStep.RTC fs src (rs.toExpr, srcRet))
    (world : Res.Wsat (ambient • r) srcRet t)
    (post : FunctionPost calls r idx rs srcRet rt t)
    (step : ThreadStep ft (kt.plug rt.toExpr, t) nextT) :
    ConfigMatch fs ft idx (ks.plug src.1, src.2) nextT := by
  cases frames with
  | nil _ =>
    have noResult := step.toResult_eq_none
    change rt.toExpr.toResult = none at noResult
    cases rt <;> contradiction
  | @cons outer callerCalls outerS outerT stack frame frames resume =>
    rcases nextT with ⟨dst, after⟩
    change ThreadStep ft ((frame.tgtContext ++ outerT).plug (.endCall rt.toExpr), t) (dst, after)
      at step
    obtain ⟨et, rfl, focus⟩ := ThreadStep.fill_tstep_inv rfl step
    obtain ⟨vt, call, rest, rfl, top, after⟩ := endCall_inv focus
    cases after
    rcases post with ⟨⟨callee, top', endSat⟩, related⟩
    have eq := List.cons.inj (top.symm.trans top')
    obtain ⟨rfl, rfl⟩ := eq
    have srcTop : srcRet.calls = call :: frame.calls := world.stateRel.2.2.1.trans top
    have same := Res.resultRel_eq related
    subst rs
    have stepS := (endCall_step (value := vt) (fns := fs) srcTop).fill
      (frame.srcContext ++ outerS)
    have progress := Relation.TransGen.tail' (path.fill (.endCall :: frame.srcContext ++ outerS)) stepS
    have nextWorld := update _ _ _ _ _ _ world endSat top
    rw [← assoc'] at nextWorld
    obtain ⟨idx', body⟩ := resume (r.1, r.2.erase call) vt vt _ _ related nextWorld rfl
    have conf := SimLocalConf.intro frames body nextWorld
    have fillS := Context.plug_append frame.srcContext outerS (.value vt)
    have fillT := Context.plug_append frame.tgtContext outerT (.value vt)
    rw [← fillS, ← fillT] at conf
    exact ⟨idx', _, .inl progress, conf⟩

private theorem filled_available {fs ft : FunctionEnv} {ambient calls ks kt stack idx}
    {src tgt : ThreadConfig}
    (frames : SimLocalFrames fs ft ambient calls ks kt stack)
    (safe : NeverStuck fs (ks.plug src.1, src.2))
    (available : Terminal tgt ∨ Reducible ft tgt)
    (returns : ∀ rt, Returns tgt rt → ∃ rs srcRet r',
      ThreadStep.RTC fs src (rs.toExpr, srcRet) ∧ Res.Wsat (ambient • r') srcRet tgt.2 ∧
      FunctionPost calls r' idx rs srcRet rt tgt.2) :
    Terminal (kt.plug tgt.1, tgt.2) ∨ Reducible ft (kt.plug tgt.1, tgt.2) := by
  rcases available with ⟨rt, ret⟩ | ⟨next, step⟩
  · cases frames with
    | nil _ => exact .inl ⟨rt, ret⟩
    | @cons outer callerCalls outerS outerT stack frame frames resume =>
      obtain ⟨rs, srcRet, _, path, _, ⟨⟨call, top, _⟩, related⟩⟩ := returns rt ret
      have safe' := safe_after safe (path.fill (.endCall :: frame.srcContext ++ outerS))
      obtain ⟨vs, value⟩ := endCall_value_of_safe (ctx := frame.srcContext ++ outerS) safe'
      have same := Res.resultRel_eq related
      have retExpr := Expr.toResult_eq_some_iff.mp ret
      rw [← same, value] at retExpr
      have step := (endCall_step (fns := ft) (value := vs) top).fill (frame.tgtContext ++ outerT)
      refine .inr ⟨((frame.tgtContext ++ outerT).plug (.value vs),
        { tgt.2 with calls := frame.calls }), ?_⟩
      change ThreadStep ft ((frame.tgtContext ++ outerT).plug (.endCall tgt.1), tgt.2) _
      rw [retExpr]
      exact step
  · exact .inr ⟨_, step.fill kt⟩

private theorem filled_terminal {fs ft : FunctionEnv} {ambient calls ks kt stack idx}
    {src tgt : ThreadConfig}
    (frames : SimLocalFrames fs ft ambient calls ks kt stack)
    (returns : ∀ rt, Returns tgt rt → ∃ rs srcRet r',
      ThreadStep.RTC fs src (rs.toExpr, srcRet) ∧ Res.Wsat (ambient • r') srcRet tgt.2 ∧
      FunctionPost calls r' idx rs srcRet rt tgt.2)
    (term : Terminal (kt.plug tgt.1, tgt.2)) :
    ∃ src', ThreadStep.RTC fs (ks.plug src.1, src.2) src' ∧ Terminal src' ∧
      ∀ result, Returns (kt.plug tgt.1, tgt.2) result → Returns src' result := by
  obtain ⟨rt, ret⟩ := term
  obtain ⟨empty, rtLocal⟩ := (Context.plug_toResult_eq_some_iff kt tgt.1).mp ret
  cases frames with
  | nil _ =>
    obtain ⟨rs, srcRet, _, path, _, _, related⟩ := returns rt rtLocal
    have same := Res.resultRel_eq related
    subst rs
    have result : Returns (rt.toExpr, srcRet) rt := Expr.toResult_eq_some_iff.mpr rfl
    refine ⟨_, path, ⟨rt, result⟩, ?_⟩
    intro rt' other
    have eq : rt = rt' := Option.some.inj (ret.symm.trans other)
    exact eq ▸ result
  | cons _ _ _ => contradiction

theorem sim_local_conf_sim {fs ft : FunctionEnv} {idx : Nat} {src tgt : ThreadConfig}
    (update : EndCallWorldUpdate) (funs : SimLocalFuns fs ft)
    (sim : SimLocalConf fs ft idx src tgt) : GlobalSim fs ft idx src tgt := by
  refine GlobalSim.coinduct fs ft (SimLocalConf fs ft) ?_ idx src tgt sim
  intro idx src tgt sim
  cases sim with
  | @intro ambient calls ks kt stack r idx src tgt frames body world =>
    cases body with
    | intro clauses =>
      intro safe _ _
      have safeLocal := neverStuck_fill_inv (ctx := ks) safe
      obtain ⟨available, returns, branch⟩ := clauses safeLocal ambient world
      refine ⟨filled_available frames safe available returns, filled_terminal frames returns, ?_⟩
      rintro ⟨dst, after⟩ step
      rcases ThreadStep.fill_step_inv_2 step with ⟨hole, rfl, focus⟩ | ⟨rt, ret⟩
      · rcases branch with stepBody | callBody
        · obtain ⟨nextS, _, _, progress, w, body⟩ := stepBody _ focus
          exact match_step frames progress w body
        · obtain ⟨innerS, innerT, name, argsS, argsT, s, callerRes, argsRes,
            eq, path, w, related, resume⟩ := callBody
          change ThreadStep ft (tgt.1, tgt.2) (hole, after) at focus
          rw [eq] at focus
          exact match_call funs frames safeLocal path w related resume focus
      · obtain ⟨rs, srcRet, _, path, w, post⟩ := returns rt ret
        have eq := Expr.toResult_eq_some_iff.mp ret
        rw [eq] at step
        exact match_return update frames safe path w post step

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.LocalAdequacy
