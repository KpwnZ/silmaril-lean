module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.UniqueRef
open CPS.Typing.Borrow (LocalLifetimeIncl)
open CPS.Typing.Shared.OwnedPointer.Client
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private noncomputable def integerType : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

private theorem child_alive (κ parent : Lft) :
    LocalLifetimeAlive (GF := GF) [] [(κ, [parent]), (parent, [])] κ := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
  intro par mem
  have eq : par = parent := by simpa using mem
  exact eq ▸ parentAlive

private theorem child_unique_subtype (parent : Lft) (fresh : AtomicLft) :
    let κ := lft_intersect parent ({fresh} : Lft)
    subtype [] [(κ, [parent]), (parent, [])] (packedUniqueRef parent (integerType (GF := GF)))
      (packedUniqueRef κ integerType) := by
  let κ := lft_intersect parent ({fresh} : Lft)
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  have incl : LocalLifetimeIncl (GF := GF) [] L κ parent := by
    intro q
    iintro _ !> _
    iapply lft_intersect_incl_l G.atomicName parent ({fresh} : Lft)
  have same := subtype_refl [] L (integerType (GF := GF))
  exact uniq_mono [] L parent κ integerType integerType incl ⟨same, same⟩

theorem shortened_unique_integer_read (parent : Lft) (fresh : AtomicLft) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
      [.hasty p.toExpr (uniqOwnership κ integerOwnership), .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] L [ret] [frame, .hasty p.toExpr (uniqOwnership parent integerOwnership)]
      (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"]))) := by
  let κ := lft_intersect parent ({fresh} : Lft)
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let long := uniqOwnership parent (integerOwnership (GF := GF))
  let short := uniqOwnership κ (integerOwnership (GF := GF))
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
    [.hasty p.toExpr short, .hasty args[0].toExpr integerOwnership, frame]⟩
  let jump := Expr.app k.toExpr [.var "result"]
  change ⊢ typedBody [] L [ret] [frame, .hasty p.toExpr long]
    (.letIn (.named "result") (.read .na1 p.toExpr) jump)
  have sub := subtype_ownership [] L (packedUniqueRef parent (integerType (GF := GF)))
    (packedUniqueRef κ integerType) (child_unique_subtype parent fresh)
  change OwnershipSubtype [] L long short 1 1 at sub
  have take := tctx_extract_hasty_further [] L p.toExpr short frame
    (tctx_extract_hasty_here [] L p.toExpr p.toExpr long short [] rfl sub)
  have closed : jump.Closed ["result"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["result"]) (by simp)
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using kClosed
  iapply type_deref_uniq_extract [] L [ret] _ [frame] κ integerOwnership integerOwnership_persistent
    integer_ownership_has_size (child_alive κ parent) p.toExpr (.named "result") jump closed take
  iintro %v
  have fixed : k.toExpr.subst "result" v.toExpr = k.toExpr :=
    subst_eq_self_of_closed _ "result" v.toExpr k.closed (by simp)
  have bind : Expr.substBinder (.named "result") v.toExpr jump = .app k.toExpr [v.toExpr] := by
    simp [jump, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bind]
  exact typed_body_jump [] [ret] ret #v[v] List.mem_cons_self

private noncomputable abbrev outerOwner (parent : Lft) : Ownership GF :=
  boxOwnership 1 (uniqOwnership parent integerOwnership)

private theorem end_and_return (κ parent : Lft) (p k inner v : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr (outerOwner parent), .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret]
      [.hasty inner.toExpr (shrIntOwnership κ), .hasty v.toExpr integerOwnership, frame,
        .hasty p.toExpr (sharedRef κ (packedUniqueRef parent (integerType (GF := GF)))).own,
        .blocked p.toExpr κ (outerOwner parent)]
      (endThenReturn k.toExpr v.toExpr)) := by
  let L : LocalCtx := [(parent, [])]
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
    [.hasty p.toExpr (outerOwner parent), .hasty args[0].toExpr integerOwnership, frame]⟩
  let innerRef : TypeCtxEntry GF := .hasty inner.toExpr (shrIntOwnership κ)
  let retained : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ (packedUniqueRef parent integerType)).own
  let result : TypeCtxEntry GF := .hasty v.toExpr integerOwnership
  let owner : TypeCtxEntry GF := .hasty p.toExpr (outerOwner parent)
  let blocked : TypeCtxEntry GF := .blocked p.toExpr κ (outerOwner parent)
  let before := [innerRef, result, frame, retained, blocked]
  let after := [innerRef, result, frame, retained, owner]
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

theorem nested_unique_lifetime_read_end (parent : Lft) (fresh : AtomicLft) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let own := boxOwnership 1 (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr own]
      (readNestedBox p.toExpr k.toExpr)) := by
  let κ := lft_intersect parent ({fresh} : Lft)
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let ty := integerType (GF := GF)
  let original := packedUniqueRef parent ty
  let shortened := packedUniqueRef κ ty
  let own := outerOwner (GF := GF) parent
  let retained : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ original).own
  let blocked := TypeCtxEntry.blocked p.toExpr κ own
  let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
    [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
  have alive := child_alive (GF := GF) κ parent
  have extract := Borrow.tctx_extract_hasty_borrow_share [] L p.toExpr shortened original κ 1 [] alive
    (child_unique_subtype parent fresh)
  have box : Borrow.ownPtrOwnership 1 original.size original.own = own :=
    Borrow.own_ptr_box 1 (uniqOwnership parent integerOwnership)
  rw [box] at extract
  have fromFrame := tctx_extract_hasty_further [] L p.toExpr (sharedRef κ shortened).own frame extract
  have reflexive : LocalLifetimeIncl (GF := GF) [] L κ κ := by
    intro q
    iintro _ !> _
    iapply lft_incl_refl G.atomicName κ
  let tail := readIntegerThenEnd (.var "inner") k.toExpr
  have closedValue (w : Value) (scope : List String) : w.toExpr.isClosed scope = true :=
    closed_weaken _ w.closed (by simp)
  have closedTail : tail.Closed ["inner"] := by
    simp [tail, readIntegerThenEnd, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.Closed,
      Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, closedValue]
  change ⊢ typedBody [] L [ret] [frame, .hasty p.toExpr own]
    (.letIn (.named "inner") (.read .na1 p.toExpr) tail)
  iapply type_deref_shr_uniq ty.toPointee [] L [ret] _ [frame, retained, blocked] κ κ p.toExpr
    alive reflexive (.named "inner") tail closedTail fromFrame
  iintro %inner
  have fixed (w arg : Value) (name : String) : w.toExpr.subst name arg.toExpr = w.toExpr :=
    subst_eq_self_of_closed _ name arg.toExpr w.closed (by simp)
  have bindInner : Expr.substBinder (.named "inner") inner.toExpr tail =
      readIntegerThenEnd inner.toExpr k.toExpr := by
    simp [tail, readIntegerThenEnd, endThenReturn, endLifetimeExpr, Expr.letIn,
      Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, fixed]
  have sharedInt : shrOwnership (ty.toPointee.shared κ) = shrIntOwnership κ := by
    funext tid vs
    change shrOwnership (integerShared κ) tid vs = shrIntOwnership κ tid vs
    rfl
  isimp only [bindInner, sharedInt, readIntegerThenEnd]
  let rest := [frame, retained, blocked]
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

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
