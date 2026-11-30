module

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

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
