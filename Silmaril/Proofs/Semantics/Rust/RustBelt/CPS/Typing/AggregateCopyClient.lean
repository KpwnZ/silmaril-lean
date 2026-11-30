module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.AggregateCopyClient
open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem aggregate_copy : PackedCopy (aggregate (GF := GF)) := by
  have integer : PackedCopy (intField (GF := GF)) := packed_copy_of_layout intLayout
  have payload : PackedCopy (packedProduct [intField, packedUnit, intField] : PackedType GF) := by
    apply product_copy
    intro ty member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact integer
    · exact unit_copy
    · exact integer
  apply sum_copy
  intro ty member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact payload
  · exact unit_copy

section

attribute [local simp] copyAndFree newExpr deleteExpr memcpyExpr Expr.letIn
  Expr.isClosed Expr.areClosed Expr.subst Expr.substEach Expr.substBinder
  Binder.names Binder.name? List.filterMap

theorem alloc_copy_free (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (src : Location) (k : Value)
    (frame : TypeCtxEntry GF) :
    let source := TypeCtxEntry.hasty (.lit (.loc src)) (sharedRef κ aggregate).own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [source, frame]⟩
    (⊢ typedBody E L [ret] [frame, source] (allocCopyFree (.lit (.loc src)) k.toExpr)) := by
  let pSrc := Expr.lit (.loc src)
  let source : TypeCtxEntry GF := TypeCtxEntry.hasty pSrc (sharedRef κ aggregate).own
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [source, frame]⟩
  let body := copyAndFree (.var "destination") pSrc k.toExpr
  have valueClosed (v : Value) (scope : List String) : v.toExpr.isClosed scope = true :=
    closed_weaken _ v.closed (by simp)
  have closedBody : body.Closed ["destination"] := by
    simp [body, pSrc, Expr.Closed, valueClosed]
  change ⊢ typedBody E L [ret] [frame, source]
    (Expr.letIn (.named "destination") (newExpr 3) body)
  iapply type_new E L [ret] [frame, source] (.named "destination") 3 body closedBody (by decide)
  iintro %dst
  have closedSubst (v : Value) : v.toExpr.subst "destination" dst.toExpr = v.toExpr :=
    subst_eq_self_of_closed _ "destination" dst.toExpr v.closed (by simp)
  have substituted : Expr.substBinder (.named "destination") dst.toExpr body =
      copyAndFree dst.toExpr pSrc k.toExpr := by
    simp [body, pSrc, closedSubst]
  let own := (aggregate (GF := GF)).own
  have sized : OwnershipHasSize own 3 := owned_size aggregate
  let empty := boxOwnership 3 (uninitOwnership (GF := GF) 3)
  let full := boxOwnership 3 own
  let destination := TypeCtxEntry.hasty dst.toExpr empty
  let filled := TypeCtxEntry.hasty dst.toExpr full
  let jump := Expr.app k.toExpr []
  let cleanup := Expr.letIn .anon (deleteExpr 3 dst.toExpr) jump
  have closedJump : jump.Closed [] := by
    simp [jump, Expr.Closed, valueClosed]
  have closedCleanup : cleanup.Closed [] := by
    simp [cleanup, jump, Expr.Closed, valueClosed]
  have allocatedSize : (3 : Int).toNat = 3 := rfl
  isimp only [substituted, allocatedSize, copyAndFree]
  iapply type_memcpy_extract E L [ret] [destination, frame, source] [frame]
    3 own empty full (sharedRef κ aggregate).own (sharedRef κ aggregate).own sized
    (write_box E L 3 _ own (uninit_ownership_has_size 3) sized)
    (read_shr E L κ aggregate aggregate_copy alive) 3 rfl dst.toExpr pSrc cleanup closedCleanup
    (tctx_extract_ctx_perm E L (.cons destination (.swap source frame [])))
  iapply type_delete E L [ret] [filled, source, frame] [source, frame]
    3 own sized dst.toExpr jump closedJump (.refl _)
  exact typed_body_jump E [ret] ret #v[] List.mem_cons_self

end

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient
