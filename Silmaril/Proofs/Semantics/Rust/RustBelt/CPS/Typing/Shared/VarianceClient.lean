module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Variance.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Variance.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.Variance
open CPS.Typing.Borrow (LocalLifetimeIncl)
open CPS.Typing.Shared.OwnedPointer.Client
open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private def integerLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

private noncomputable def sharedRefLayout (κ : Lft) (ty : PackedType GF) : FracturedCopyLayout GF where
  size := 1
  own := (sharedRef κ ty).own
  own_size := (sharedRef κ ty).property.2.1
  own_copy := by
    intro tid vs
    change Persistent (shrOwnership (ty.shared κ) tid vs)
    letI (l : Location) := ty.property.1 κ tid l
    unfold shrOwnership
    split <;> infer_instance

private theorem fractured_layout_subtype (L : LocalCtx) (source target : FracturedCopyLayout GF)
    (size : source.size = target.size)
    (own : ∀ tid vs, source.own tid vs ⊢ target.own tid vs) :
    subtype [] L
      (packPointee (copyLayoutSharing source) source.size source.own_size)
      (packPointee (copyLayoutSharing target) target.size target.own_size) := by
  intro q
  iintro _ !> _
  have fields :
      type_incl (packPointee (copyLayoutSharing source) source.size source.own_size)
        (packPointee (copyLayoutSharing target) target.size target.own_size) =
      iprop(⌜source.size = target.size⌝ ∗
        (□ ∀ tid vs, source.own tid vs -∗ target.own tid vs) ∗
        (□ ∀ κ tid l, fracturedShared source.own κ tid l -∗ fracturedShared target.own κ tid l)) := rfl
  rw [fields]
  isplitl []
  · ipureintro
    exact size
  isplitl []
  · iintro !> %tid %vs Hown
    iapply own tid vs $$ Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%vs, Hcells, Hown⟩
  iexists vs
  iframe Hcells
  inext
  iapply own tid vs $$ Hown

private theorem child_alive (κ parent : Lft) :
    LocalLifetimeAlive (GF := GF) [] [(κ, [parent]), (parent, [])] κ := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
  intro par mem
  have eq : par = parent := by simpa using mem
  exact eq ▸ parentAlive

private theorem shorten_and_widen (parent : Lft) (fresh : AtomicLft) (n : Int) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    subtype [] L (sharedRef parent (literalIntegerType (GF := GF) n))
      (sharedRef κ (packPointee (copyLayoutSharing integerLayout) 1 integerLayout.own_size)) := by
  let κ := lft_intersect parent ({fresh} : Lft)
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let literal := refinedIntegerLayout (GF := GF) (fun z => z = n)
  let flipped := refinedIntegerLayout (GF := GF) (fun z => n = z)
  let flippedTy := packPointee (copyLayoutSharing flipped) 1 flipped.own_size
  let intTy := packPointee (copyLayoutSharing (integerLayout (GF := GF))) 1 integerLayout.own_size
  have changeLiteral : eqtype [] L (literalIntegerType (GF := GF) n) flippedTy := by
    constructor
    · refine fractured_layout_subtype L literal flipped rfl ?_
      intro tid vs
      dsimp only [literal, flipped, refinedIntegerLayout]
      iintro %shape
      obtain ⟨z, hv, hz⟩ := shape
      ipureintro
      exact ⟨z, hv, hz.symm⟩
    · refine fractured_layout_subtype L flipped literal rfl ?_
      intro tid vs
      dsimp only [literal, flipped, refinedIntegerLayout]
      iintro %shape
      obtain ⟨z, hv, hz⟩ := shape
      ipureintro
      exact ⟨z, hv, hz.symm⟩
  have widen : subtype [] L flippedTy intTy := by
    refine fractured_layout_subtype L flipped integerLayout rfl ?_
    intro tid vs
    dsimp only [flipped, refinedIntegerLayout, integerLayout, integerOwnership]
    iintro %shape
    obtain ⟨z, hv, _⟩ := shape
    ipureintro
    exact ⟨z, hv⟩
  have shorten : LocalLifetimeIncl (GF := GF) [] L κ parent := by
    intro q
    iintro _ !> _
    iapply lft_intersect_incl_l G.atomicName parent ({fresh} : Lft)
  exact subtype_trans [] L _ (sharedRef parent flippedTy) _
    (shr_proper' [] L parent _ _ changeLiteral).1
    (shr_mono [] L parent κ flippedTy intTy shorten widen)

private theorem end_and_return (κ parent : Lft) (p k inner v : Value)
    (own outer original : Ownership GF) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret]
      [.hasty inner.toExpr (shrIntOwnership κ), .hasty v.toExpr integerOwnership,
        .hasty p.toExpr outer, frame, .hasty p.toExpr original, .blocked p.toExpr κ own]
      (endThenReturn k.toExpr v.toExpr)) := by
  let L : LocalCtx := [(parent, [])]
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
    [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
  let result : TypeCtxEntry GF := .hasty v.toExpr integerOwnership
  let owner : TypeCtxEntry GF := .hasty p.toExpr own
  let prefixCtx : TypeCtx GF := [.hasty inner.toExpr (shrIntOwnership κ), result,
    .hasty p.toExpr outer, frame, .hasty p.toExpr original]
  let before := prefixCtx ++ [.blocked p.toExpr κ own]
  let after := prefixCtx ++ [owner]
  let jump := Expr.app k.toExpr [v.toExpr]
  change ⊢ typedBody [] ((κ, [parent]) :: L) [ret] before (.letIn .anon endLifetimeExpr jump)
  have closed : jump.Closed [] := by
    simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, v.closed]
  have unblock : UnblockTctx κ before after := by
    dsimp only [before, after, prefixCtx, List.cons_append, List.nil_append, owner]
    infer_instance
  have keepOwner : TypeCtxIncl [] L after [owner, result, frame] := by
    intro tid q
    simp only [after, prefixCtx, List.cons_append, List.nil_append, typeCtx]
    iintro _ _ HL ⟨_, Hvalue, _, Hframe, _, Howner, _⟩
    imodintro
    iframe HL Howner Hvalue Hframe
  iapply type_endlft [] L [ret] before after κ [parent] jump closed unblock
  iapply typed_body_tctx_incl [] L [ret] keepOwner jump
  exact typed_body_jump [] [ret] ret #v[v] List.mem_cons_self

theorem nested_shared_lifetime_read_end (parent : Lft) (fresh : AtomicLft) (n : Int) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let own := boxOwnership 1 (sharedRef parent (literalIntegerType n)).own
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr own]
      (readNestedBox p.toExpr k.toExpr)) := by
  let κ := lft_intersect parent ({fresh} : Lft)
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let original := sharedRef parent (literalIntegerType (GF := GF) n)
  let intTy := packPointee (copyLayoutSharing (integerLayout (GF := GF))) 1 integerLayout.own_size
  let converted := sharedRef κ intTy
  let outerLayout := sharedRefLayout κ intTy
  let own := boxOwnership 1 original.own
  let outerView : TypeCtxEntry GF := .hasty p.toExpr (shrCopyOwnership κ outerLayout.own)
  let retained : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ original).own
  let blocked : TypeCtxEntry GF := .blocked p.toExpr κ own
  let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
    [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
  have alive := child_alive (GF := GF) κ parent
  have extract := Borrow.tctx_extract_hasty_borrow_share [] L p.toExpr converted original κ 1 [] alive
    (shorten_and_widen (GF := GF) parent fresh n)
  have box : Borrow.ownPtrOwnership 1 original.size original.own = own :=
    Borrow.own_ptr_box 1 original.own
  rw [box] at extract
  have fromFrame : TypeCtxExtractHasty [] L p.toExpr (shrCopyOwnership κ outerLayout.own)
      [frame, .hasty p.toExpr own] [frame, retained, blocked] := by
    have shape : (sharedRef κ converted).own = shrCopyOwnership κ outerLayout.own := rfl
    rw [shape] at extract
    exact tctx_extract_hasty_further [] L p.toExpr _ frame extract
  let tail := readIntegerThenEnd (.var "inner") k.toExpr
  have closedValue (w : Value) (scope : List String) : w.toExpr.isClosed scope = true :=
    closed_weaken _ w.closed (by simp)
  have closedTail : tail.Closed ["inner"] := by
    simp [tail, readIntegerThenEnd, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.Closed,
      Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, closedValue]
  change ⊢ typedBody [] L [ret] [frame, .hasty p.toExpr own]
    (.letIn (.named "inner") (.read .na1 p.toExpr) tail)
  iapply type_deref_shr_copy_extract [] L [ret] _ [frame, retained, blocked] κ outerLayout rfl alive
    p.toExpr (.named "inner") tail closedTail fromFrame
  iintro %inner
  have fixed (w arg : Value) (name : String) : w.toExpr.subst name arg.toExpr = w.toExpr :=
    subst_eq_self_of_closed _ name arg.toExpr w.closed (by simp)
  have bindInner : Expr.substBinder (.named "inner") inner.toExpr tail =
      readIntegerThenEnd inner.toExpr k.toExpr := by
    simp [tail, readIntegerThenEnd, endThenReturn, endLifetimeExpr, Expr.letIn,
      Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, fixed]
  isimp only [bindInner, readIntegerThenEnd]
  let innerView : TypeCtxEntry GF := .hasty inner.toExpr (shrIntOwnership κ)
  have innerOwn : outerLayout.own = shrIntOwnership κ := by
    funext tid vs
    change shrOwnership (integerShared κ) tid vs = shrIntOwnership κ tid vs
    rfl
  have innerEntry : TypeCtxEntry.hasty inner.toExpr outerLayout.own = innerView :=
    congrArg (TypeCtxEntry.hasty inner.toExpr) innerOwn
  isimp only [innerEntry]
  let rest := [outerView, frame, retained, blocked]
  let next := endThenReturn k.toExpr (.var "result")
  have closedNext : next.Closed ["result"] := by
    simp [next, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.Closed,
      Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, closedValue]
  have atHead := tctx_extract_hasty_here_eq [] L inner.toExpr inner.toExpr (shrIntOwnership κ)
    [frame, retained, blocked] rfl
  have extractInner : TypeCtxExtractHasty [] L inner.toExpr (shrIntOwnership κ)
      [outerView, innerView, frame, retained, blocked] rest :=
    tctx_extract_hasty_further [] L inner.toExpr (shrIntOwnership κ) outerView atHead
  iapply type_deref_shr_int_extract [] L [ret] _ rest κ alive inner.toExpr
    (.named "result") next closedNext extractInner
  iintro %v
  have bindResult : Expr.substBinder (.named "result") v.toExpr next = endThenReturn k.toExpr v.toExpr := by
    simp [next, endThenReturn, endLifetimeExpr, Expr.letIn, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, fixed]
  isimp only [bindResult]
  exact end_and_return κ parent p k inner v own (shrCopyOwnership κ outerLayout.own)
    (sharedRef κ original).own frame

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance
