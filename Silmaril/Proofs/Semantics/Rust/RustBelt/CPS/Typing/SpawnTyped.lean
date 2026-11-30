module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF] [TokenG GF]
local bi (IProp GF)

private theorem worker_call_closed (f arg : Value) (scope : List String) (mem : "_k" ∈ scope) :
    (spawnWorkerCall f.toExpr arg.toExpr (.var "_k")).Closed scope := by
  have f := closed_weaken _ f.closed (larger := scope) (by simp)
  have a := closed_weaken _ arg.closed (larger := scope) (by simp)
  simp [spawnWorkerCall, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
    Binder.names, Binder.name?, List.filterMap, f, a, mem]

theorem wp_spawn_worker (E : ExternalCtx) (sig : FunctionParams GF 1)
    (parent : NaInvPoolName) (f arg : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) E [] (sig.external κ))
    (sendArg : Send sig.args[0]) (sendResult : Send sig.result) :
    ⊢ lftCtx -∗ externalCtx E -∗ functionOwnership (fun _ : Unit => sig) parent [f] -∗
      packedBox sig.args[0] parent [arg] -∗
      ∀ c : Location, finishHandle c (fun r => packedBox sig.result parent [r]) -∗
        WP (Expr.app (spawnWorker f arg).toExpr [Expr.lit (.loc c)]) {{ _v, True }} := by
  iintro #HLft #HE Hfn Harg %c Hfinish
  let h : Value := .lit (.loc c)
  let finishAt := spawnFinishBody finishFn h
  let k : Value := .recursive (.named "_k") [.named "r"] finishAt (by
    have closed := closed_weaken _ finishFn.closed (larger := ["_k", "r"]) (by simp)
    simpa [finishAt, h, spawnFinishBody, Value.toExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using closed)
  let pending := spawnWorkerCall f.toExpr arg.toExpr (.var "_k")
  have pendingClosed : pending.Closed (Binder.names [.anon, .named "_k"]) :=
    worker_call_closed f arg ["_k"] (by simp)
  have enterCode : unaryBody .anon (.named "c") (spawnWorkerBody f.toExpr arg.toExpr) h =
      Expr.app (Value.recursive .anon [.named "_k"] pending pendingClosed).toExpr [k.toExpr] := by
    have finish := subst_eq_self_of_closed _ "c" h.toExpr finishFn.closed (by simp)
    have worker := subst_eq_self_of_closed _ "c" h.toExpr f.closed (by simp)
    have box := subst_eq_self_of_closed _ "c" h.toExpr arg.closed (by simp)
    simp [spawnWorkerBody, spawnWorkerCall, Expr.letCont, Expr.letIn, unaryBody, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, h, k, pending,
      finishAt, spawnFinishBody, endLifetimeExpr, finish, worker, box]
    exact ⟨rfl, rfl⟩
  have address : h.toExpr = Expr.lit (.loc c) := rfl
  have closed : (spawnWorkerBody f.toExpr arg.toExpr).Closed (Binder.names [.anon, .named "c"]) :=
    (spawnWorker f arg).closed
  have enter := wp_rec_one (GF := GF) .anon (.named "c") (spawnWorkerBody f.toExpr arg.toExpr)
    closed h (fun _ => iprop(True))
  rw [address] at enter
  iunfold spawnWorker
  iapply enter
  inext
  isimp only [enterCode]
  iapply wp_rec_one .anon (.named "_k") pending pendingClosed k
  inext
  have callCode : unaryBody .anon (.named "_k") pending k =
      callValues f (Vector.singleton arg) k := by
    have worker := subst_eq_self_of_closed _ "_k" k.toExpr f.closed (by simp)
    have box := subst_eq_self_of_closed _ "_k" k.toExpr arg.closed (by simp)
    simp [pending, spawnWorkerCall, callValues, endCallCont, endCallBody, endLifetimeExpr,
      Expr.letIn, unaryBody, Expr.substBinder, Expr.subst, Expr.substEach,
      Binder.names, Binder.name?, List.filterMap, worker, box]
    rfl
  isimp only [callCode]
  iapply fupd_wp
  imod NonAtomicInvariant.alloc (GF := GF) with ⟨%child, Hpool⟩
  imodintro
  iapply wp_call_once_in_child E sig parent child f arg k env sendArg $$
    HLft HE Hpool Hfn Harg [Hfinish]
  iunfold callResult
  iintro %receiver %r Hreceiver _ Hresult
  iunfold k
  iapply wp_rec_one (.named "_k") (.named "r") finishAt _ r
  inext
  have finishCode : unaryBody (.named "_k") (.named "r") finishAt r =
      .app finishFn.toExpr [h.toExpr, r.toExpr] := by
    have f := subst_eq_self_of_closed _ "r" r.toExpr finishFn.closed (by simp)
    let self := Expr.recursive (.named "_k") [.named "r"] finishAt
    have f' := subst_eq_self_of_closed _ "_k" self finishFn.closed (by simp)
    have v := subst_eq_self_of_closed _ "_k" self r.closed (by simp)
    simp [finishAt, spawnFinishBody, unaryBody, Expr.substBinder, Expr.subst, Expr.substEach, h, f]
    exact ⟨f', rfl, v⟩
  isimp only [finishCode, h]
  ihave Hpublish := finish_result_publication sig.result parent c $$ Hfinish
  iunfold spawnFinishResult at Hpublish
  iapply Hpublish $$ %receiver %r Hreceiver
  iunfold packedBox at Hresult
  iunfold packedBox
  iapply box_ownership_send _ _ sendResult receiver parent [r] $$ Hresult

private theorem spawn_after_let_closed (k arg : Value) :
    (spawnLibraryAfterLet k.toExpr arg.toExpr).Closed (Binder.names [.anon, .named "call_once"]) := by
  have ret := closed_weaken _ k.closed (larger := ["r", "join", "call_once"]) (by simp)
  have box := closed_weaken _ arg.closed (larger := ["_k", "c", "call_once"]) (by simp)
  simp [spawnLibraryAfterLet, spawnBoxWith, spawnWorkerExpr, spawnWorkerBody, spawnWorkerCall,
    spawnFn, spawnBody, spawnAfterAlloc, boxHandleTailWith, boxHandleOutput, finishFn,
    finishBody, newExpr, newFn, endLifetimeExpr, Expr.letCont, Expr.letIn, Expr.Closed,
    Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, Value.toExpr]
  exact ⟨ret, box⟩

private theorem spawn_after_let_subst (f k arg : Value) :
    Expr.substBinder (.named "call_once") f.toExpr (spawnLibraryAfterLet k.toExpr arg.toExpr) =
      spawnBoxWith (some k.toExpr) (spawnWorker f arg).toExpr := by
  have ret := subst_eq_self_of_closed _ "call_once" f.toExpr k.closed (by simp)
  have box := subst_eq_self_of_closed _ "call_once" f.toExpr arg.closed (by simp)
  simp [spawnLibraryAfterLet, spawnBoxWith, spawnWorkerExpr, spawnWorkerBody, spawnWorkerCall,
    spawnWorker, spawnFn, spawnBody, spawnAfterAlloc, boxHandleTailWith, boxHandleOutput,
    finishFn, finishBody, newExpr, newFn, endLifetimeExpr, Expr.letCont, Expr.letIn,
    Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap,
    Value.toExpr]
  exact ⟨ret, box⟩

theorem wp_spawn_library_body (fty retty : PackedType GF) (fwf : TyWf fty) (rwf : TyWf retty)
    (sendF : Send fty) (sendR : Send retty) (f k arg : Value)
    (typed : TypedVal f (packedUnaryFunction (spawnCallOnceParams fty retty fwf rwf)).own)
    (κ : Lft) (L : LocalCtx) (parent : NaInvPoolName) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx (spawnFunctionExternal fty retty fwf rwf κ) -∗
      NonAtomicInvariant.own parent ⊤ -∗ localCtx L -∗ packedBox fty parent [arg] -∗
      (∀ b : Value, NonAtomicInvariant.own parent ⊤ -∗ localCtx L -∗
        packedBox (joinHandleType retty) parent [b] -∗
        WP (Expr.app k.toExpr [b.toExpr]) {{ post }}) -∗
      WP (spawnLibraryBody f k.toExpr arg.toExpr) {{ post }} := by
  let E := spawnFunctionExternal fty retty fwf rwf κ
  let sig := spawnCallOnceParams fty retty fwf rwf
  iintro #HLft #HE Hpool Hlocal Harg Hret
  iunfold spawnLibraryBody
  iapply wp_spawn_let (.named "call_once") f.toExpr _ (spawn_after_let_closed k arg)
  ihave Htyped := typed E L
  iunfold typedInstruction at Htyped
  ihave Htyped := Htyped $$ %parent HLft HE Hpool Hlocal []
  · iunfold typeCtx
    itrivial
  iapply wp_wand $$ Htyped
  iintro %f' ⟨Hpool, Hlocal, Hfn⟩
  inext
  isimp only [spawn_after_let_subst f' k arg]
  iapply wp_spawn_box_return E L parent retty (spawnWorker f' arg) k post $$
    HLft HE Hpool Hlocal [Hfn Harg] Hret
  icases (type_ctx_value parent f' (packedUnaryFunction sig).own).mp $$ Hfn with Hfn
  have own : (packedUnaryFunction sig).own = functionOwnership (fun _ : Unit => sig) := rfl
  isimp only [own] at Hfn
  have worker := wp_spawn_worker E sig parent f' arg
    (spawn_call_once_external_sat fty retty fwf rwf κ) sendF sendR
  have input : sig.args[0] = fty := rfl
  have output : sig.result = retty := rfl
  rw [input, output] at worker
  iapply worker $$ HLft HE Hfn Harg

private theorem library_body_subst (f k arg : Value) :
    (spawnLibraryBody f (.var "return") (.var "f")).substValues
      [.anon, .named "return", .named "f"] [spawnLibraryFn f, k, arg] =
        some (spawnLibraryBody f k.toExpr arg.toExpr) := by
  have fArg := subst_eq_self_of_closed _ "f" arg.toExpr f.closed (by simp)
  have fRet := subst_eq_self_of_closed _ "return" k.toExpr f.closed (by simp)
  have argRet := subst_eq_self_of_closed _ "return" k.toExpr arg.closed (by simp)
  simp [spawnLibraryBody, spawnLibraryAfterLet, spawnBoxWith, spawnWorkerExpr, spawnWorkerBody,
    spawnWorkerCall, spawnFn, spawnBody, spawnAfterAlloc, boxHandleTailWith, boxHandleOutput,
    finishFn, finishBody, newExpr, newFn, endLifetimeExpr, Expr.letCont, Expr.letIn,
    Expr.substValues, Expr.substList, Expr.substBinder, Expr.subst, Expr.substEach, Binder.names,
    Binder.name?, List.filterMap, Value.toExpr]
  exact ⟨argRet, (congrArg (fun e => e.subst "return" k.toExpr) fArg).trans fRet⟩

theorem spawn_type (fty retty : PackedType GF) (fwf : TyWf fty) (rwf : TyWf retty)
    (sendF : Send fty) (sendR : Send retty) (f : Value)
    (typed : TypedVal f (packedUnaryFunction (spawnCallOnceParams fty retty fwf rwf)).own) :
    TypedVal (spawnLibraryFn f) (spawnFunctionType fty retty fwf rwf).own := by
  let fp := fun _ : Unit => spawnFunctionParams fty retty fwf rwf
  let params := Vector.singleton (.named "f" : Binder)
  let body := spawnLibraryBody f (.var "return") (.var "f")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) := by
    have checked := (spawnLibraryFn f).closed
    exact checked
  have checked (x : Unit) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args) (functionBody .anon (.named "return") params body closed k args) := by
    let arg := args[0]
    have single : args = Vector.singleton arg := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have values : args.toList = [arg] := congrArg Vector.toList single
    have inputs : functionInputs (fp x) args = [.hasty arg.toExpr (packedBox fty)] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduce : functionBody .anon (.named "return") params body closed k args =
        spawnLibraryBody f k.toExpr arg.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (library_body_subst f k arg)
    let ret := returnCont κ k (packedBox (joinHandleType retty))
    change ⊢ typedBody (spawnFunctionExternal fty retty fwf rwf κ) [(κ, [])] [ret] _
      (functionBody .anon (.named "return") params body closed k args)
    rw [inputs, reduce]
    iunfold typedBody
    iintro %parent #HLft #HE Hpool Hlocal Hcont Hinput
    icases (type_ctx_value parent arg (packedBox fty)).mp $$ Hinput with Harg
    iapply wp_spawn_library_body fty retty fwf rwf sendF sendR f k arg typed κ [(κ, [])] parent
      (fun _ => iprop(True)) $$ HLft HE Hpool Hlocal Harg [Hcont]
    iintro %b Hpool Hlocal Hbox
    have jump : ⊢ typedBody (spawnFunctionExternal fty retty fwf rwf κ) [(κ, [])] [ret]
        [.hasty b.toExpr (packedBox (joinHandleType retty))] (.app k.toExpr [b.toExpr]) :=
      typed_body_jump (spawnFunctionExternal fty retty fwf rwf κ) [ret] ret
        (Vector.singleton b) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %parent HLft HE Hpool Hlocal Hcont [Hbox]
    iapply (type_ctx_value parent b (packedBox (joinHandleType retty))).mpr $$ Hbox
  intro E L
  iunfold typedInstruction
  iintro %parent _ _ Hpool Hlocal _
  iapply wp_value (show Language.IntoVal (spawnLibraryFn f).toExpr (spawnLibraryFn f) from ⟨rfl⟩)
  iframe Hpool Hlocal
  iapply (type_ctx_value parent (spawnLibraryFn f) (spawnFunctionType fty retty fwf rwf).own).mpr
  have own : (spawnFunctionType fty retty fwf rwf).own = functionOwnership fp := rfl
  isimp only [own]
  have value := function_value_own fp .anon (.named "return") params body closed checked parent
  change ⊢ functionOwnership fp parent [spawnLibraryFn f] at value
  iapply value

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
