module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnBoxed

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI
open Iris.ProgramLogic
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

omit [TokenG GF] in
/-- Evaluate the RHS, then pay the actual CPS let beta step. -/
theorem wp_spawn_let (binder : Binder) (left body : Expr)
    (closed : body.Closed (Binder.names [.anon, binder])) (post : Value → IProp GF) :
    (WP left {{ v, ▷ WP (Expr.substBinder binder v.toExpr body) {{ post }} }}) ⊢
      WP (Expr.letIn binder left body) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_spawn_let binder left body closed post

/-- Frozen `spawn_spec` (`lang/lib/spawn.v:64–81`) for a value argument.
Allocate the two cells, initialize the flag, and supply the actual child
application and parent result with their respective exclusive handles. -/
theorem wp_spawn (child : Value) (result post : Value → IProp GF) :
    ⊢ (∀ c : Location, finishHandle c result -∗
        WP (Expr.app child.toExpr [Expr.lit (.loc c)]) {{ _v, True }}) -∗
      (∀ c : Location, joinHandle c result -∗ post (.lit (.loc c))) -∗
      WP (spawnExpr child) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_spawn child result post

/-- Invoke frozen spawn and store the returned linear join handle in the
fresh one-cell wrapper box. The parent retains its pool, local context,
and frame. -/
theorem wp_spawn_box (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (child : Value) (frame : IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      (∀ c : Location, finishHandle c (fun r => packedBox ty tid [r]) -∗
        WP (Expr.app child.toExpr [Expr.lit (.loc c)]) {{ _v, True }}) -∗ frame -∗
      WP (spawnBoxExpr child) {{ b, NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗
        packedBox (joinHandleType ty) tid [b] ∗ frame }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_spawn_box E L tid ty child frame

/-- Allocate the protocol and box, then jump directly to the library
wrapper's return continuation after the store. -/
theorem wp_spawn_box_return (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (child k : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      (∀ c : Location, finishHandle c (fun r => packedBox ty tid [r]) -∗
        WP (Expr.app child.toExpr [Expr.lit (.loc c)]) {{ _v, True }}) -∗
      (∀ b : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox (joinHandleType ty) tid [b] -∗
        WP (Expr.app k.toExpr [b.toExpr]) {{ post }}) -∗
      WP (spawnBoxWith (some k.toExpr) child.toExpr) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_spawn_box_with E L tid ty child (some k) post

/-- The actual beta substitution for the frozen boxed join closure. -/
theorem join_box_body_subst (k box : Value) :
    (joinBoxBody (.var "return") (.var "c")).substValues
      [.anon, .named "return", .named "c"] [joinBoxFn, k, box] =
        some (joinBoxBody k.toExpr box.toExpr) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.join_box_body_subst k box

/-- The substituted join body starts with the delayed box ownership.
Its first non-atomic read makes the exclusive handle and box freeability
available for the protocol join and the outer delete. -/
theorem wp_join_box_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (k box : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (joinHandleType ty) tid [box] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗
      WP (joinBoxBody k.toExpr box.toExpr) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_join_box_body E L tid ty k box post

/-- The boxed join wrapper moves the handle out of its cell, consumes
the protocol, deletes the now-uninitialized wrapper box, and invokes
the caller's continuation with the result and original resources. -/
theorem wp_join_box (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (k box : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (joinHandleType ty) tid [box] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗ WP (joinBoxExpr k box) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_join_box E L tid ty k box post

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
