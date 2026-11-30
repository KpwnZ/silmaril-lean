module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Behavior.Defs

/-!
# POPL 2020 local function simulation

This specializes the frozen
[`sim/local.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/local.v#L15-146)
to the paper's resource, world, value relation and call-exit condition.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

abbrev LocalPost := Res → Nat → Result → State → Result → State → Prop

/-- Local body simulation under any compatible frame. An ordinary target step
is matched by source progress or a smaller stutter index. An over-call clause
matches the callee and arguments and suspends both contexts until a related
return with the restored target call stack. -/
coinductive LocalBody (fs ft : FunctionEnv) (post : LocalPost) :
    Res → Nat → ThreadConfig → ThreadConfig → Prop where
  | intro {r : Res} {idx : Nat} {src tgt : ThreadConfig} (clauses :
      NeverStuck fs src → ∀ (frame : Res), Res.Wsat (Op.op frame r) src.2 tgt.2 →
        (Terminal tgt ∨ Reducible ft tgt) ∧
        (∀ rt, Returns tgt rt → ∃ (rs : Result) (srcState : State) (r' : Res),
          ThreadStep.RTC fs src (rs.toExpr, srcState) ∧
          Res.Wsat (Op.op frame r') srcState tgt.2 ∧ post r' idx rs srcState rt tgt.2) ∧
        ((∀ (tgt' : ThreadConfig), ThreadStep ft tgt tgt' → ∃ src' r' idx',
          (ThreadStep.TC fs src src' ∨ (idx' < idx ∧ src' = src)) ∧
          Res.Wsat (Op.op frame r') src'.2 tgt'.2 ∧ LocalBody fs ft post r' idx' src' tgt') ∨
        (∃ (ks kt : Context) (name : String) (argsS argsT : List Result) (srcState : State)
            (contextRes argsRes : Res),
          tgt.1 = kt.plug (.call (.value [.fnPtr name]) (argsT.map Result.toExpr)) ∧
          ThreadStep.RTC fs src
            (ks.plug (.call (.value [.fnPtr name]) (argsS.map Result.toExpr)), srcState) ∧
          Res.Wsat (Op.op frame (Op.op contextRes argsRes)) srcState tgt.2 ∧
          List.Forall₂ (Res.ResultRel argsRes) argsS argsT ∧
          ∀ r' vs vt srcState' tgtState', Res.ValueRel r' vs vt →
            Res.Wsat (Op.op frame (Op.op contextRes r')) srcState' tgtState' →
            tgt.2.calls = tgtState'.calls →
            ∃ idx', LocalBody fs ft post (Op.op contextRes r') idx'
              (ks.plug (.value vs), srcState') (kt.plug (.value vt), tgtState')))) :
      LocalBody fs ft post r idx src tgt

/-- Frozen `fun_post`. The callee has one call to exit before returning to its caller. -/
def FunctionPost (callerCalls : ActiveCalls) : LocalPost :=
  fun r _ rs _ rt tgt =>
    (∃ call, tgt.calls = call :: callerCalls ∧ Res.EndCallSat r call) ∧ Res.ResultRel r rs rt

def SimLocalFun (fs ft : FunctionEnv) (fnS fnT : FunctionDef) : Prop :=
  ∀ r es et (argsS argsT : List Value) src tgt,
    List.Forall₂ (Res.ValueRel r) argsS argsT →
    Expr.substArgs fnS.binders argsS fnS.body = some es →
    Expr.substArgs fnT.binders argsT fnT.body = some et →
    ∃ idx, LocalBody fs ft (FunctionPost tgt.calls) r idx (.initCall es, src) (.initCall et, tgt)

def SimLocalFuns (fs ft : FunctionEnv) : Prop :=
  ∀ (name : String) fnS, fs[name]? = some fnS → ∃ fnT,
    ft[name]? = some fnT ∧ fnS.binders.length = fnT.binders.length ∧ SimLocalFun fs ft fnS fnT

/-- Frozen [`has_main`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/instance.v#L88-90).
The closure proof is carried by `FunctionDef`. -/
def HasMain (fns : FunctionEnv) : Prop :=
  ∃ fn, fns["main"]? = some fn ∧ fn.binders = []

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
