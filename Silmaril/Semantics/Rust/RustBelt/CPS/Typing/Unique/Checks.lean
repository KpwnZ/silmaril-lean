module

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Ownership arm of the artifact's `int` type (`typing/int.v:9–16`). -/
private def intOwn : Ownership GF := fun _ vs =>
  iprop(⌜∃ z : Int, vs = [.lit (.int z)]⌝)

omit [TypeG GF] in
private theorem int_sized : OwnershipHasSize (intOwn (GF := GF)) 1 := by
  intro tid vs
  iunfold intOwn
  iintro %h
  obtain ⟨_, rfl⟩ := h
  ipureintro
  rfl

private def lifetimes (κ parent : Lft) : LocalCtx := [(κ, [parent, parent]), (parent, [])]

private theorem alive (κ parent : Lft) : LocalLifetimeAlive (GF := GF) [] (lifetimes κ parent) κ := by
  have base : LocalLifetimeAlive (GF := GF) [] (lifetimes κ parent) parent :=
    lctx_lft_alive_local [] _ parent [] (by simp [lifetimes]) (by simp)
  apply lctx_lft_alive_local [] _ κ [parent, parent] (by simp [lifetimes])
  intro par mem
  have eq : par = parent := by simpa using mem
  exact eq ▸ base

private def writeThen (p : Value) (n : Int) (e : Expr) : Expr :=
  .letIn .anon (.write .na1 p.toExpr (.lit (.int n))) e

-- The second write and the continuation both require the returned reference and context.
private theorem unique_int_writes (κ parent : Lft) (l : Location) (k : Value) :
    let p := Value.lit (.loc l)
    let own := uniqOwnership (GF := GF) κ intOwn
    let ret : ContCtxEntry GF :=
      ⟨k, lifetimes κ parent, 1, fun args => [.hasty args[0].toExpr own]⟩
    (⊢ typedBody [] (lifetimes κ parent) [ret]
      [.hasty p.toExpr own, .hasty (.lit (.int 17)) intOwn, .hasty (.lit (.int 42)) intOwn]
      (writeThen p 17 (writeThen p 42 (.app k.toExpr [p.toExpr])))) := by
  dsimp only
  let p := Value.lit (.loc l)
  let ret : ContCtxEntry GF :=
    ⟨k, lifetimes κ parent, 1, fun args => [.hasty args[0].toExpr (uniqOwnership κ intOwn)]⟩
  let tail := Expr.app k.toExpr [p.toExpr]
  have closedTail : tail.Closed [] := by
    change (k.toExpr.isClosed [] && true) = true
    simpa using k.closed
  have closedWrite : (writeThen p 42 tail).Closed [] := by
    change (tail.isClosed [] && true) = true
    simpa using closedTail
  change ⊢ typedBody [] (lifetimes κ parent) [ret]
    [.hasty p.toExpr (uniqOwnership κ intOwn), .hasty (Value.lit (.int 17)).toExpr intOwn,
      .hasty (Value.lit (.int 42)).toExpr intOwn]
    (Expr.letIn .anon (.write .na1 p.toExpr (Value.lit (.int 17)).toExpr)
      (Expr.letIn .anon (.write .na1 p.toExpr (Value.lit (.int 42)).toExpr) tail))
  iapply type_assign_uniq [] (lifetimes κ parent) [ret] _ κ intOwn int_sized (alive κ parent)
    p (.lit (.int 17)) (Expr.letIn .anon (.write .na1 p.toExpr (Value.lit (.int 42)).toExpr) tail)
    closedWrite
  iapply type_assign_uniq [] (lifetimes κ parent) [ret] [] κ intOwn int_sized (alive κ parent)
    p (.lit (.int 42)) tail closedTail
  exact typed_body_jump [] [ret] ret (Vector.singleton p) List.mem_cons_self

omit [TypeG GF] in
private theorem int_copy : OwnershipCopy (intOwn (GF := GF)) := by
  intro tid vs
  unfold intOwn
  infer_instance

private def readSecond (l : Location) (k : Value) (first : Expr) : Expr :=
  .letIn (.named "second") (.read .na1 (.lit (.loc l)))
    (.app k.toExpr [.lit (.loc l), .var "second", first])

-- Both copied integers and the recovered reference reach a continuation
-- that requires the original local context.
private theorem unique_int_reads (κ parent : Lft) (l : Location) (k : Value) :
    let p := Value.lit (.loc l)
    let own := uniqOwnership (GF := GF) κ intOwn
    let ret : ContCtxEntry GF := ⟨k, lifetimes κ parent, 3, fun args =>
      [.hasty args[0].toExpr own, .hasty args[1].toExpr intOwn, .hasty args[2].toExpr intOwn]⟩
    (⊢ typedBody [] (lifetimes κ parent) [ret] [.hasty p.toExpr own]
      (Expr.letIn (.named "first") (.read .na1 p.toExpr) (readSecond l k (.var "first")))) := by
  let p := Value.lit (.loc l)
  let ret : ContCtxEntry GF := ⟨k, lifetimes κ parent, 3, fun args =>
    [.hasty args[0].toExpr (uniqOwnership κ intOwn),
      .hasty args[1].toExpr intOwn, .hasty args[2].toExpr intOwn]⟩
  change ⊢ typedBody [] (lifetimes κ parent) [ret] [.hasty p.toExpr (uniqOwnership κ intOwn)]
    (Expr.letIn (.named "first") (.read .na1 p.toExpr) (readSecond l k (.var "first")))
  have closedSecond : (readSecond l k (.var "first")).Closed ["first"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["second", "first"]) (by simp)
    simpa [readSecond, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      List.filterMap] using kClosed
  iapply type_deref_uniq [] (lifetimes κ parent) [ret] [] κ intOwn int_copy int_sized
    (alive κ parent) p (.named "first") (readSecond l k (.var "first")) closedSecond
  iintro %first
  have fixed (v : Value) (name : String) (arg : Value) : v.toExpr.subst name arg.toExpr = v.toExpr :=
    subst_eq_self_of_closed _ name arg.toExpr v.closed (by simp)
  have bindFirst : Expr.substBinder (.named "first") first.toExpr (readSecond l k (.var "first")) =
      Expr.letIn (.named "second") (.read .na1 p.toExpr) (.app k.toExpr [p.toExpr, .var "second", first.toExpr]) := by
    simp [readSecond, p, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach, Binder.names,
      Binder.name?, fixed]
    rfl
  isimp only [bindFirst]
  let tail := Expr.app k.toExpr [p.toExpr, .var "second", first.toExpr]
  have closedTail : tail.Closed ["second"] := by
    change (k.toExpr.isClosed ["second"] && (first.toExpr.isClosed ["second"] && true)) = true
    have kClosed := closed_weaken _ k.closed (larger := ["second"]) (by simp)
    have firstClosed := closed_weaken _ first.closed (larger := ["second"]) (by simp)
    simp [kClosed, firstClosed]
  iapply type_deref_uniq [] (lifetimes κ parent) [ret] [.hasty first.toExpr intOwn] κ intOwn
    int_copy int_sized (alive κ parent) p (.named "second") tail closedTail
  iintro %second
  have bindSecond : Expr.substBinder (.named "second") second.toExpr tail =
      .app k.toExpr [p.toExpr, second.toExpr, first.toExpr] := by
    simp [tail, p, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bindSecond]
  exact typed_body_jump [] [ret] ret #v[p, second, first] List.mem_cons_self

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
