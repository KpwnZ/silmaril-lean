module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Borrow.ShareClient CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private noncomputable def integerType : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 integer_ownership_has_size

private theorem shared_integer_own (κ : Lft) :
    (sharedRef κ (integerType (GF := GF))).own = shrIntOwnership κ := by
  funext tid vs
  change shrOwnership (integerShared κ) tid vs = shrIntOwnership κ tid vs
  rfl

private theorem wp_end_marker (post : Value → IProp GF) :
    (▷ post (.lit .poison)) ⊢ WP endMarker @ (∅ : CoPset) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have base (heap : Heap) : BaseStep.Reducible (endMarker, heap) :=
    ⟨[], .lit .poison, heap, [], rfl, .control (.beta (by simp [Expr.toValue]) rfl rfl)⟩
  refine Entails.trans ?_ (wp_lift_pure_det_step_no_fork (E := (∅ : CoPset)) (s := .NotStuck) ∅
    (e₂ := Expr.lit .poison) (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iapply wp_value (show Language.IntoVal (Expr.lit .poison) (Value.lit .poison) from ⟨rfl⟩)
    iexact H
  · intro heap obs result next children prim
    obtain ⟨hobs, step⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) prim
    unfold endMarker Expr.letIn at step
    cases step with
    | control step =>
      cases step with
      | beta _ _ eq => exact ⟨hobs, rfl, (Option.some.inj eq).symm, rfl⟩

private theorem end_shared_scope (κ parent : Lft) (p : Expr) (frame : TypeCtxEntry GF)
    (k v : Value) :
    ⊢ typedBody [] [(κ, [parent]), (parent, [])] [returnAfterShare parent p frame k]
      [.hasty p (shrIntOwnership κ), .hasty v.toExpr integerOwnership,
        .hasty p (shrIntOwnership κ), .blocked p κ (uniqOwnership parent integerOwnership), frame]
      (endThenReturn k.toExpr v.toExpr) := by
  let ret := returnAfterShare parent p frame k
  let jump := Expr.app k.toExpr [v.toExpr]
  have closed : jump.Closed [] := by
    simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, v.closed]
  let next := Value.recursive .anon [.anon] jump closed
  have bind (post : Value → IProp GF) :
      WP endMarker {{ w, WP (Expr.app next.toExpr [w.toExpr]) {{ post }} }} ⊢
        WP (endThenReturn k.toExpr v.toExpr) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : Context))
  iunfold typedBody
  isimp only [typeCtx, localCtx, localLifetime]
  iintro %tid HLft HE Hpool ⟨⟨%fresh, %shape, Htok, #Hend⟩, Hparent, _⟩ HC
    ⟨_, Hvalue, _, Hblocked, Hframe, _⟩
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName fresh) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  iapply bind
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endMarker) rfl LawfulSet.empty_subset $$ Hdeath
  iapply wp_end_marker
  inext
  iintro Hdead
  ihave Hdead : lft_dead G.atomicName κ $$ [Hdead]
  · rw [shape]
    iapply (lft_dead_or G.atomicName (List.foldr lft_intersect static [parent]) fresh).mp
    iright
    iexact Hdead
  let rest : TypeCtx GF := [.hasty v.toExpr integerOwnership, frame]
  imod unblock_tctx_head tid p κ (uniqOwnership parent integerOwnership) rest $$
    Hdead [Hblocked Hvalue Hframe] with Hctx
  · simp only [typeCtx, rest]
    iframe Hblocked Hvalue Hframe
  imodintro
  isimp only [next]
  iapply wp_rec_one .anon .anon jump closed (.lit .poison)
  inext
  have reduced : unaryBody .anon .anon jump (.lit .poison) = jump := rfl
  isimp only [reduced]
  let args : Vector Value ret.arity := Vector.singleton v
  have hjump := typed_body_jump [] [ret] ret args List.mem_cons_self
  unfold typedBody at hjump
  have lifetimes : ret.lifetimes = [(parent, [])] := rfl
  have inputs : ret.inputs args = .hasty p (uniqOwnership parent integerOwnership) :: rest := rfl
  have call : Expr.app ret.continuation.toExpr (args.toList.map Value.toExpr) = jump := rfl
  simp only [lifetimes, inputs, call] at hjump
  iapply hjump $$ %tid HLft HE Hpool [Hparent] HC Hctx
  isimp only [localCtx, localLifetime]
  iframe Hparent

theorem share_read_end (κ parent : Lft) (base : Location) (frame : TypeCtxEntry GF) (k : Value) :
    let p := offsetPath base
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [returnAfterShare parent p frame k]
      [frame, .hasty p (uniqOwnership parent integerOwnership)]
      (.letIn (.named "value") (.read .na1 p) (endThenReturn k.toExpr (.var "value")))) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let p := offsetPath base
  let ty := integerType (GF := GF)
  let ref := TypeCtxEntry.hasty p (shrIntOwnership (GF := GF) κ)
  let unique : TypeCtxEntry GF := .hasty p (uniqOwnership parent integerOwnership)
  let blocked : TypeCtxEntry GF := .blocked p κ (uniqOwnership parent integerOwnership)
  let ret := returnAfterShare parent p frame k
  change ⊢ typedBody [] L [ret] [frame, unique]
    (.letIn (.named "value") (.read .na1 p) (endThenReturn k.toExpr (.var "value")))
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  have incl : LocalLifetimeIncl (GF := GF) [] L κ parent := by
    intro q
    simp only [L, localCtxAt, localLifetimeAt]
    iintro ⟨⟨%fresh, %shape, _, _⟩, _, _⟩ !> _
    rw [shape]
    have lhs : List.foldr lft_intersect static [parent] = parent := by
      simp [lft_intersect, static, disjUnion_empty_right]
    rw [lhs]
    iapply lft_intersect_incl_l G.atomicName parent fresh
  have closed : (endThenReturn k.toExpr (.var "value")).Closed ["value"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["value"]) (by simp)
    simpa [endThenReturn, endMarker, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using kClosed
  have extract := tctx_extract_hasty_share [] L p ty ty κ parent [] alive incl
    (subtype_refl [] L ty)
  have ownEq : (sharedRef κ ty).own = shrIntOwnership κ := shared_integer_own κ
  rw [ownEq] at extract
  have fromFrame := tctx_extract_hasty_further [] L p (shrIntOwnership κ) frame extract
  have readBody := type_deref_shr_int_extract [] L [ret] [frame, unique] [frame, ref, blocked]
    κ alive p (.named "value") (endThenReturn k.toExpr (.var "value")) closed fromFrame
  iapply readBody
  iintro %v
  have fixed : k.toExpr.subst "value" v.toExpr = k.toExpr :=
    subst_eq_self_of_closed _ "value" v.toExpr k.closed (by simp)
  have instantiate : Expr.substBinder (.named "value") v.toExpr
      (endThenReturn k.toExpr (.var "value")) = endThenReturn k.toExpr v.toExpr := by
    simp [endThenReturn, endMarker, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach,
      Binder.names, Binder.name?, List.filterMap, fixed]
  isimp only [instantiate]
  have perm : [ref, .hasty v.toExpr integerOwnership, frame, ref, blocked].Perm
      [ref, .hasty v.toExpr integerOwnership, ref, blocked, frame] := by
    exact (List.perm_append_singleton frame [ref, blocked]).symm.cons
      (.hasty v.toExpr integerOwnership) |>.cons ref
  iapply typed_body_tctx_incl [] L [ret] (tctx_incl_perm [] L perm) _
  exact end_shared_scope κ parent p frame k v

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
