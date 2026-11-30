module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Checks

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open Packed (boolPacked)

variable {GF : BundledGFunctors} [G : TypeG GF] [TokenG GF]
local bi (IProp GF)

private def boolWorkerCall (arg : Value) (k : Expr) : Expr :=
  .app boolCallOnce.toExpr
    [.recursive .anon [.named "_r"] (.letIn .anon endLifetimeExpr (.app k [.var "_r"])), arg.toExpr]

private def boolWorkerBody (arg : Value) : Expr :=
  .letCont (.named "_k") [.named "r"] (.app finishFn.toExpr [.var "c", .var "r"])
    (boolWorkerCall arg (.var "_k"))

private theorem workerCallClosed (arg : Value) (scope : List String) (mem : "_k" ∈ scope) :
    (boolWorkerCall arg (.var "_k")).Closed scope := by
  have f := closed_weaken _ boolCallOnce.closed (larger := scope) (by simp)
  have a := closed_weaken _ arg.closed (larger := scope) (by simp)
  simp [boolWorkerCall, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
    Binder.names, Binder.name?, List.filterMap, f, a, mem]

private theorem workerClosed (arg : Value) :
    (boolWorkerBody arg).Closed (Binder.names [.anon, .named "c"]) := by
  have body := workerCallClosed arg ["_k", "c"] (by simp)
  have f := closed_weaken _ finishFn.closed (larger := ["_k", "r", "c"]) (by simp)
  simp [boolWorkerBody, Expr.letCont, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
    Binder.names, Binder.name?, List.filterMap, body, f]

/-- The actual spawned closure takes the fresh protocol address and
executes the frozen `letcall` shape on the boxed Boolean environment. -/
def boxedBoolWorker (arg : Value) : Value :=
  .recursive .anon [.named "c"] (boolWorkerBody arg) (workerClosed arg)

private theorem wp_bool_worker (E : ExternalCtx) (parent : NaInvPoolName) (arg : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ packedBox (boolPacked (GF := GF)) parent [arg] -∗
      ∀ c : Location, finishHandle c (fun r => packedBox boolPacked parent [r]) -∗
        WP (Expr.app (boxedBoolWorker arg).toExpr [Expr.lit (.loc c)]) {{ _v, True }} := by
  iintro #HLft #HE Harg %c Hfinish
  let h : Value := .lit (.loc c)
  let finishBodyAt := spawnFinishBody finishFn h
  let k : Value := .recursive (.named "_k") [.named "r"] finishBodyAt (by
    have f := closed_weaken _ finishFn.closed (larger := ["_k", "r"]) (by simp)
    simpa [finishBodyAt, h, spawnFinishBody, Value.toExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using f)
  let pending := boolWorkerCall arg (.var "_k")
  have pendingClosed : pending.Closed (Binder.names [.anon, .named "_k"]) :=
    workerCallClosed arg ["_k"] (by simp)
  have code : unaryBody .anon (.named "c") (boolWorkerBody arg) h =
      Expr.app (Value.recursive .anon [.named "_k"] pending pendingClosed).toExpr [k.toExpr] := by
    have f := subst_eq_self_of_closed _ "c" (Value.lit (.loc c)).toExpr finishFn.closed (by simp)
    have b := subst_eq_self_of_closed _ "c" (Value.lit (.loc c)).toExpr boolCallOnce.closed (by simp)
    have a := subst_eq_self_of_closed _ "c" (Value.lit (.loc c)).toExpr arg.closed (by simp)
    simp [boolWorkerBody, boolWorkerCall, Expr.letCont, Expr.letIn, unaryBody, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap,
      h, k, pending, finishBodyAt, spawnFinishBody, endLifetimeExpr, f, b, a]
    exact ⟨rfl, rfl⟩
  have address : h.toExpr = Expr.lit (.loc c) := rfl
  have enter := wp_rec_one (GF := GF) .anon (.named "c") (boolWorkerBody arg) (workerClosed arg) h
    (fun _ => iprop(True))
  rw [address] at enter
  iunfold boxedBoolWorker
  iapply enter
  inext
  isimp only [code]
  iapply wp_rec_one .anon (.named "_k") pending pendingClosed k
  inext
  have resume : unaryBody .anon (.named "_k") pending k =
      callValues boolCallOnce (Vector.singleton arg) k := by
    have b := subst_eq_self_of_closed _ "_k" k.toExpr boolCallOnce.closed (by simp)
    have a := subst_eq_self_of_closed _ "_k" k.toExpr arg.closed (by simp)
    simp [pending, boolWorkerCall, callValues, endCallCont, endCallBody, endLifetimeExpr,
      Expr.letIn, unaryBody, Expr.substBinder, Expr.subst, Expr.substEach,
      Binder.names, Binder.name?, List.filterMap, b, a]
    rfl
  isimp only [resume]
  iapply fupd_wp
  imod NonAtomicInvariant.alloc (GF := GF) with ⟨%child, Hpool⟩
  imodintro
  let sig := boolCallSignature (GF := GF)
  have env (κ : Lft) : Packed.ExternalCtxSat (GF := GF) E [] (sig.external κ) := by
    intro q
    iintro _ !> _
    isimp only [sig, boolCallSignature]
    iunfold externalCtx
    itrivial
  have inputs : functionInputs sig (Vector.singleton arg) =
      [.hasty arg.toExpr (packedBox (boolPacked (GF := GF)))] := rfl
  have out : sig.result = boolPacked := rfl
  have run := type_call_iris_values E () (fun _ => sig) (Vector.singleton arg) 1 child boolCallOnce k env
  rw [inputs, out] at run
  have send : Packed.Send (boolPacked (GF := GF)) := fun _ _ _ => .rfl
  iapply run $$ HLft HE Hpool [] [] [Harg] [Hfinish]
  · iapply lft_tok_static
  · iapply bool_call_once_own
  · iapply (type_ctx_value child arg (packedBox boolPacked)).mpr
    iunfold packedBox at Harg
    iunfold packedBox
    iapply box_ownership_send _ _ send parent child [arg] $$ Harg
  · iunfold callResult
    iintro %receiver %r Hreceiver _ Hresult
    iunfold k
    iapply wp_rec_one (.named "_k") (.named "r") finishBodyAt _ r
    inext
    have finishCode : unaryBody (.named "_k") (.named "r") finishBodyAt r =
        .app finishFn.toExpr [h.toExpr, r.toExpr] := by
      have f := subst_eq_self_of_closed _ "r" r.toExpr finishFn.closed (by simp)
      let self := Expr.recursive (.named "_k") [.named "r"] finishBodyAt
      have f' := subst_eq_self_of_closed _ "_k" self finishFn.closed (by simp)
      have v := subst_eq_self_of_closed _ "_k" self r.closed (by simp)
      simp [finishBodyAt, spawnFinishBody, unaryBody, Expr.substBinder, Expr.subst, Expr.substEach, h, f]
      exact ⟨f', rfl, v⟩
    isimp only [finishCode, h]
    ihave Hfinish := finish_result_publication boolPacked parent c $$ Hfinish
    iunfold spawnFinishResult at Hfinish
    iapply Hfinish $$ %receiver %r Hreceiver
    iunfold packedBox at Hresult
    iunfold packedBox
    iapply box_ownership_send _ _ send receiver parent [r] $$ Hresult

/-- Allocate the protocol and boxed handle, publish by the real child
closure, then invoke the boxed join wrapper and return to the parent.
The initial resources contain the Boolean argument box and caller frame. -/
theorem fork_bool_allocate_publish_join_return (E : ExternalCtx) (parent : NaInvPoolName)
    (κ : Lft) (k : Value) (arg : Location) (frame : IProp GF) :
    let child := boxedBoolWorker (.lit (.loc arg))
    let tail := Expr.app joinBoxFn.toExpr [k.toExpr, .var "handle"]
    (⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗ localCtx [(κ, [])] -∗
      contCtxEntry parent (returnCont κ k (packedBox boolPacked)) -∗
      packedBox (boolPacked (GF := GF)) parent [.lit (.loc arg)] -∗ frame -∗
      WP (Expr.letIn (.named "handle") (spawnBoxExpr child) tail) {{ _v, frame }}) := by
  let child := boxedBoolWorker (.lit (.loc arg))
  let tail := Expr.app joinBoxFn.toExpr [k.toExpr, .var "handle"]
  have tailClosed : tail.Closed (Binder.names [.anon, .named "handle"]) := by
    have f := closed_weaken _ joinBoxFn.closed (larger := ["handle"]) (by simp)
    have k := closed_weaken _ k.closed (larger := ["handle"]) (by simp)
    simp [tail, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      List.filterMap, f, k]
  let next := Value.recursive .anon [.named "handle"] tail tailClosed
  have bind :
      WP (spawnBoxExpr child) {{ b, WP (Expr.app next.toExpr [b.toExpr]) {{ _v, frame }} }} ⊢
        WP (Expr.letIn (.named "handle") (spawnBoxExpr child) tail) {{ _v, frame }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  dsimp only
  iintro #HLft #HE Hpool Hlocal Hk Harg Hframe
  iapply bind
  ihave Hspawn := wp_spawn_box E [(κ, [])] parent boolPacked child frame $$
    HLft HE Hpool Hlocal [Harg] Hframe
  · iapply wp_bool_worker E parent (.lit (.loc arg)) $$ HLft HE Harg
  iapply wp_wand $$ Hspawn
  iintro %b ⟨Hpool, Hlocal, Hbox, Hframe⟩
  iapply wp_rec_one .anon (.named "handle") tail tailClosed b
  inext
  have code : unaryBody .anon (.named "handle") tail b = joinBoxExpr k b := by
    have f := subst_eq_self_of_closed _ "handle" b.toExpr joinBoxFn.closed (by simp)
    have fixed := subst_eq_self_of_closed _ "handle" b.toExpr k.closed (by simp)
    simp [tail, joinBoxExpr, unaryBody, Expr.substBinder, Expr.subst, Expr.substEach, f, fixed]
  isimp only [code]
  iapply wp_join_box E [(κ, [])] parent boolPacked k b (fun _ => frame) $$
    HLft HE Hpool Hlocal Hbox [Hk Hframe]
  iintro %r Hpool Hlocal Hresult
  iunfold contCtxEntry at Hk
  isimp only [returnCont] at Hk
  ihave Hcontinue := Hk $$ %(Vector.singleton r) Hpool Hlocal [Hresult]
  · have input : ([TypeCtxEntry.hasty (Vector.singleton r)[0].toExpr (packedBox boolPacked)] :
        TypeCtx GF) = [.hasty r.toExpr (packedBox boolPacked)] := rfl
    isimp only [input]
    iapply (type_ctx_value parent r (packedBox boolPacked)).mpr $$ Hresult
  have args : (Vector.singleton r).toList.map Value.toExpr = [r.toExpr] := rfl
  isimp only [args] at Hcontinue
  iapply wp_wand $$ Hcontinue
  iintro %_ _
  iexact Hframe

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
