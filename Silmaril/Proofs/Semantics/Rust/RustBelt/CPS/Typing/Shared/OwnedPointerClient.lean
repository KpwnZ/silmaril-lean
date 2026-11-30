module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.OwnedPointer
open CPS.Typing.Shared.OwnedPointer.Client
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private noncomputable def integerType : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

private noncomputable abbrev nestedOwner : Ownership GF := boxOwnership 1 (boxOwnership 1 integerOwnership)

private theorem end_and_return (κ parent : Lft) (p k inner v : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr nestedOwner, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret]
      [.hasty inner.toExpr (shrIntOwnership κ), .hasty v.toExpr integerOwnership, frame,
        .hasty p.toExpr (sharedRef κ (packedBox (integerType (GF := GF)))).own,
        .blocked p.toExpr κ nestedOwner]
      (endThenReturn k.toExpr v.toExpr)) := by
  let L : LocalCtx := [(parent, [])]
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
    [.hasty p.toExpr nestedOwner, .hasty args[0].toExpr integerOwnership, frame]⟩
  let innerRef : TypeCtxEntry GF := .hasty inner.toExpr (shrIntOwnership κ)
  let outerRef : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ (packedBox integerType)).own
  let result : TypeCtxEntry GF := .hasty v.toExpr integerOwnership
  let owner : TypeCtxEntry GF := .hasty p.toExpr nestedOwner
  let blocked : TypeCtxEntry GF := .blocked p.toExpr κ nestedOwner
  let before := [innerRef, result, frame, outerRef, blocked]
  let after := [innerRef, result, frame, outerRef, owner]
  let jump := Expr.app k.toExpr [v.toExpr]
  change ⊢ typedBody [] ((κ, [parent]) :: L) [ret] before (.letIn .anon endLifetimeExpr jump)
  have closed : jump.Closed [] := by
    simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, v.closed]
  have unblock : UnblockTctx κ before after := by
    dsimp only [before, after, owner, blocked]
    infer_instance
  have keepOwner : TypeCtxIncl [] L after [owner, result, frame] := by
    intro tid q
    simp only [after, typeCtx]
    iintro _ _ HL ⟨_, Hvalue, Hframe, _, Howner, _⟩
    imodintro
    iframe HL Howner Hvalue Hframe
  iapply type_endlft [] L [ret] before after κ [parent] jump closed unblock
  iapply typed_body_tctx_incl [] L [ret] keepOwner jump
  exact typed_body_jump [] [ret] ret #v[v] List.mem_cons_self

theorem nested_box_shared_read_end (κ parent : Lft) (p k : Value) (frame : TypeCtxEntry GF) :
    let own := boxOwnership 1 (boxOwnership 1 integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr own]
      (readNestedBox p.toExpr k.toExpr)) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let ty := integerType (GF := GF)
  let ptr := packedBox ty
  let own := nestedOwner (GF := GF)
  let outerRef : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ ptr).own
  let blocked := TypeCtxEntry.blocked p.toExpr κ own
  let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
    [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  have extract := Borrow.tctx_extract_hasty_borrow_share [] L p.toExpr ptr ptr κ 1 [] alive
    (subtype_refl [] L ptr)
  have box : Borrow.ownPtrOwnership 1 ptr.size ptr.own = own := by
    change Borrow.ownPtrOwnership 1 1 (packedBox ty).own = boxOwnership 1 (boxOwnership 1 integerOwnership)
    rw [Borrow.own_ptr_box, packedBox_own]
    rfl
  rw [box] at extract
  have fromFrame := tctx_extract_hasty_further [] L p.toExpr (sharedRef κ ptr).own frame extract
  let tail := readIntegerThenEnd (.var "inner") k.toExpr
  have closedValue (w : Value) (scope : List String) : w.toExpr.isClosed scope = true :=
    closed_weaken _ w.closed (by simp)
  have closedTail : tail.Closed ["inner"] := by
    simp [tail, readIntegerThenEnd, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.Closed,
      Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, closedValue]
  change ⊢ typedBody [] L [ret] [frame, .hasty p.toExpr own]
    (.letIn (.named "inner") (.read .na1 p.toExpr) tail)
  iapply type_deref_shr_own 1 ty [] L [ret] _ [frame, outerRef, blocked] κ p.toExpr alive
    (.named "inner") tail closedTail fromFrame
  iintro %inner
  have fixed (w arg : Value) (name : String) : w.toExpr.subst name arg.toExpr = w.toExpr :=
    subst_eq_self_of_closed _ name arg.toExpr w.closed (by simp)
  have bindInner : Expr.substBinder (.named "inner") inner.toExpr tail =
      readIntegerThenEnd inner.toExpr k.toExpr := by
    simp [tail, readIntegerThenEnd, endThenReturn, endLifetimeExpr, Expr.letIn,
      Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, fixed]
  have sharedInt : (sharedRef κ ty).own = shrIntOwnership κ := by
    funext tid vs
    change shrOwnership (integerShared κ) tid vs = shrIntOwnership κ tid vs
    rfl
  isimp only [bindInner, sharedInt, readIntegerThenEnd]
  let rest := [frame, outerRef, blocked]
  let next := endThenReturn k.toExpr (.var "result")
  have closedNext : next.Closed ["result"] := by
    simp [next, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap, closedValue]
  have extractInner := tctx_extract_hasty_here_eq [] L inner.toExpr inner.toExpr (shrIntOwnership κ) rest rfl
  iapply type_deref_shr_int_extract [] L [ret] _ rest κ alive inner.toExpr
    (.named "result") next closedNext extractInner
  iintro %v
  have bindResult : Expr.substBinder (.named "result") v.toExpr next = endThenReturn k.toExpr v.toExpr := by
    simp [next, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, fixed]
  isimp only [bindResult]
  exact end_and_return κ parent p k inner v frame

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
