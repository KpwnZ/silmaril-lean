module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Checks

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open Packed (boolPacked)

variable {GF : BundledGFunctors} [G : TypeG GF] [TokenG GF]
local bi (IProp GF)

/-- The actual spawned closure takes the fresh protocol address and
executes the frozen `letcall` shape on the boxed Boolean environment. -/
def boxedBoolWorker (arg : Value) : Value := spawnWorker boolCallOnce arg

private theorem wp_bool_worker (E : ExternalCtx) (parent : NaInvPoolName) (arg : Value) :
    ⊢ lftCtx -∗ externalCtx E -∗ packedBox (boolPacked (GF := GF)) parent [arg] -∗
      ∀ c : Location, finishHandle c (fun r => packedBox boolPacked parent [r]) -∗
        WP (Expr.app (boxedBoolWorker arg).toExpr [Expr.lit (.loc c)]) {{ _v, True }} := by
  let sig := boolCallSignature (GF := GF)
  have env (κ : Lft) : Packed.ExternalCtxSat (GF := GF) E [] (sig.external κ) := by
    intro q
    iintro _ !> _
    isimp only [sig, boolCallSignature]
    iunfold externalCtx
    itrivial
  have input : sig.args[0] = boolPacked := rfl
  have output : sig.result = boolPacked := rfl
  have send : Packed.Send (boolPacked (GF := GF)) := fun _ _ _ => .rfl
  have run := wp_spawn_worker E sig parent boolCallOnce arg env send send
  rw [input, output] at run
  iunfold boxedBoolWorker
  iintro HLft HE Harg
  iapply run $$ HLft HE [] Harg
  iapply bool_call_once_own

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
