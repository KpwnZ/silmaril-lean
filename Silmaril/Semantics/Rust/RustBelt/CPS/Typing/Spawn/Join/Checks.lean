module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Join.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Protocol.Checks

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Lifetime
open Operational (Location)
open Packed (boolPacked)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

/-- Compose the actual fork and finish with the consuming join and the
parent's CPS continuation. The join carries the parent-index result, pool,
and local context to that continuation and retains the caller's frame. -/
theorem fork_bool_publish_join_return (E : ExternalCtx) (parent : NaInvPoolName)
    (κ : Lft) (k : Value) (arg c : Location) (frame : IProp GF) :
    let box := packedBox (boolPacked (GF := GF))
    let fork := Expr.fork (callValues boolCallOnce (Vector.singleton (.lit (.loc arg)))
      (spawnFinishCont finishFn (.lit (.loc c))))
    let tail := Expr.letIn (.named "r") (joinExpr c) (.app k.toExpr [.var "r"])
    (⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗ localCtx [(κ, [])] -∗
      contCtxEntry parent (returnCont κ k box) -∗ box parent [.lit (.loc arg)] -∗
      mapsto c 1 (completionValue false) -∗ mapsto (c.shift 1) 1 (.lit .poison) -∗
      freeable c 1 2 -∗ frame -∗ WP (Expr.letIn .anon fork tail) {{ _v, frame }}) := by
  let box := packedBox (boolPacked (GF := GF))
  let fork := Expr.fork (callValues boolCallOnce (Vector.singleton (.lit (.loc arg)))
    (spawnFinishCont finishFn (.lit (.loc c))))
  let jump := Expr.app k.toExpr [.var "r"]
  let tail := Expr.letIn (.named "r") (joinExpr c) jump
  have jumpClosed : jump.Closed (Binder.names [.anon, .named "r"]) := by
    have closed := closed_weaken _ k.closed (larger := ["r"]) (by simp)
    change (k.toExpr.isClosed ["r"] && true) = true
    simpa only [Bool.and_true] using closed
  have tailClosed : tail.Closed [] := by
    have joinClosed : (joinExpr c).isClosed [] = true := rfl
    simp only [tail, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, List.append_nil,
      show jump.isClosed (Binder.names [.anon, .named "r"]) = true from jumpClosed,
      joinClosed, Bool.and_true]
  let afterFork := Value.recursive .anon [.anon] tail tailClosed
  let afterJoin := Value.recursive .anon [.named "r"] jump jumpClosed
  have forkBind :
      WP fork {{ v, WP (Expr.app afterFork.toExpr [v.toExpr]) {{ _v, frame }} }} ⊢
        WP (Expr.letIn .anon fork tail) {{ _v, frame }} :=
    wp_bind (EvContext.fill ([.appR afterFork [] []] : CPS.Context))
  have joinBind :
      WP (joinExpr c) {{ v, WP (Expr.app afterJoin.toExpr [v.toExpr]) {{ _v, frame }} }} ⊢
        WP tail {{ _v, frame }} :=
    wp_bind (EvContext.fill ([.appR afterJoin [] []] : CPS.Context))
  dsimp only
  iintro HLft HE Hpool Hlocal Hk Hbox Hflag Hdata Hfree Hframe
  iapply forkBind
  ihave Hfork := fork_bool_call_once_publish E parent arg c frame $$
    HLft HE Hpool Hbox Hflag Hdata Hfree Hframe
  isimp only [fork]
  iapply wp_wand $$ Hfork
  iintro %v ⟨_, Hpool, Hjoin, Hframe⟩
  iapply wp_rec_one .anon .anon tail tailClosed v
  inext
  iunfold unaryBody, Expr.substBinder
  iapply joinBind
  let held := iprop(NonAtomicInvariant.own parent ⊤ ∗ localCtx (GF := GF) [(κ, [])] ∗
    contCtxEntry parent (returnCont κ k box) ∗ frame)
  ihave Hjoin := wp_join c (fun r => box parent [r]) held $$ Hjoin [Hpool Hlocal Hk Hframe]
  · iunfold held
    iframe
  iapply wp_wand $$ Hjoin
  iintro %r ⟨Hresult, Hheld⟩
  iunfold held at Hheld
  icases Hheld with ⟨Hpool, Hlocal, Hk, Hframe⟩
  iapply wp_rec_one .anon (.named "r") jump jumpClosed r
  inext
  have fixed := subst_eq_self_of_closed _ "r" r.toExpr k.closed (by simp)
  have jumpCode : unaryBody .anon (.named "r") jump r = Expr.app k.toExpr [r.toExpr] := by
    simp [jump, unaryBody, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [jumpCode]
  iunfold contCtxEntry at Hk
  isimp only [returnCont] at Hk
  ihave Hcontinue := Hk $$ %(Vector.singleton r) Hpool Hlocal [Hresult]
  · have input : ([TypeCtxEntry.hasty (Vector.singleton r)[0].toExpr box] : TypeCtx GF) =
        [.hasty r.toExpr box] := rfl
    isimp only [input]
    iapply (type_ctx_value parent r box).mpr $$ Hresult
  have args : (Vector.singleton r).toList.map Value.toExpr = [r.toExpr] := rfl
  isimp only [args] at Hcontinue
  iapply wp_wand $$ Hcontinue
  iintro %_ _
  iexact Hframe

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
