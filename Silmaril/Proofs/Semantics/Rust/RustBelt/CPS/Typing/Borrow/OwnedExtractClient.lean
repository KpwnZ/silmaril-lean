module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Borrow.OwnedExtractClient CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

omit [TypeG GF] in
private theorem literal_sized (z : Int) : OwnershipHasSize (integerLiteralOwnership (GF := GF) z) 1 := by
  intro tid vs
  iunfold integerLiteralOwnership
  iintro %eq
  subst vs
  ipureintro
  rfl

private noncomputable def literalType (z : Int) : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerLiteralOwnership z, literal_sized z, by
      intro tid vs
      unfold integerLiteralOwnership
      infer_instance⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

private noncomputable def integerType : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

private theorem literal_subtype (E : ExternalCtx) (L : LocalCtx) (z : Int) :
    subtype E L (literalType (GF := GF) z) integerType := by
  intro q
  iintro _ !> _
  have fields :
      type_incl (literalType (GF := GF) z) integerType =
        iprop(⌜(1 : Nat) = 1⌝ ∗
          (□ ∀ (tid : NaInvPoolName) (vs : List Value), integerLiteralOwnership z tid vs -∗ integerOwnership tid vs) ∗
          (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Operational.Location),
            fracturedShared (integerLiteralOwnership z) κ tid l -∗ fracturedShared integerOwnership κ tid l)) := rfl
  rw [fields]
  ihave #Hown : □ ∀ (tid : NaInvPoolName) (vs : List Value),
      integerLiteralOwnership z tid vs -∗ integerOwnership tid vs $$ []
  · iintro !> %tid %vs
    iunfold integerLiteralOwnership
    iunfold integerOwnership
    iintro %eq
    ipureintro
    exact ⟨z, eq⟩
  isplitl []
  · ipureintro
    trivial
  iframe Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%values, Hcells, Hliteral⟩
  iexists values
  iframe Hcells
  inext
  iapply Hown $$ %tid %values Hliteral

private theorem end_and_delete (κ parent : Lft) (z : Int) (p k v : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret]
      [.hasty p.toExpr (shrIntOwnership κ), .hasty v.toExpr integerOwnership, frame,
        .hasty p.toExpr (sharedRef κ (literalType z)).own,
        .blocked p.toExpr κ (boxOwnership 1 (integerLiteralOwnership z))]
      (endDeleteReturn p.toExpr k.toExpr v.toExpr)) := by
  let L : LocalCtx := [(parent, [])]
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
    [.hasty args[0].toExpr integerOwnership, frame]⟩
  let input := TypeCtxEntry.hasty p.toExpr (shrIntOwnership (GF := GF) κ)
  let readResult : TypeCtxEntry GF := .hasty v.toExpr integerOwnership
  let retained : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ (literalType z)).own
  let own := boxOwnership 1 (integerLiteralOwnership (GF := GF) z)
  let owner := TypeCtxEntry.hasty p.toExpr own
  let blocked := TypeCtxEntry.blocked p.toExpr κ own
  let before := [input, readResult, frame, retained, blocked]
  let after := [input, readResult, frame, retained, owner]
  let jump := Expr.app k.toExpr [v.toExpr]
  let dispose := Expr.letIn .anon (deleteExpr 1 p.toExpr) jump
  change ⊢ typedBody [] ((κ, [parent]) :: L) [ret] before (.letIn .anon endLifetimeExpr dispose)
  have closedJump : jump.Closed [] := by
    simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, v.closed]
  have closedDispose : dispose.Closed [] := by
    simpa [dispose, deleteExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap, deleteFn.closed, p.closed] using closedJump
  have unblock : UnblockTctx κ before after := by
    dsimp only [before, after, blocked, owner]
    infer_instance
  have keepOwner : TypeCtxIncl [] L after [owner, readResult, frame] := by
    intro tid q
    simp only [after, typeCtx]
    iintro _ _ HL ⟨_, Hv, Hframe, _, Howner, _⟩
    imodintro
    iframe HL Howner Hv Hframe
  iapply type_endlft [] L [ret] before after κ [parent] dispose closedDispose unblock
  iapply typed_body_tctx_incl [] L [ret] keepOwner dispose
  iapply type_delete [] L [ret] [owner, readResult, frame] [readResult, frame]
    1 (integerLiteralOwnership z) (literal_sized z) p.toExpr jump closedJump (List.Perm.refl _)
  exact typed_body_jump [] [ret] ret #v[v] List.mem_cons_self

theorem borrow_share_read_end_delete (κ parent : Lft) (z : Int) (p k : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret]
      [frame, .hasty p.toExpr (boxOwnership 1 (integerLiteralOwnership z))]
      (readEndDelete p.toExpr k.toExpr)) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let source := literalType (GF := GF) z
  let target := integerType (GF := GF)
  let own := boxOwnership 1 (integerLiteralOwnership (GF := GF) z)
  let retained : TypeCtxEntry GF := .hasty p.toExpr (sharedRef κ source).own
  let blocked := TypeCtxEntry.blocked p.toExpr κ own
  let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
    [.hasty args[0].toExpr integerOwnership, frame]⟩
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  have extract := tctx_extract_hasty_borrow_share [] L p.toExpr target source κ 1 [] alive
    (literal_subtype [] L z)
  have box : ownPtrOwnership 1 source.size source.own = own :=
    own_ptr_box 1 (integerLiteralOwnership z)
  have shared : (sharedRef κ target).own = shrIntOwnership κ := by
    funext tid vs
    change shrOwnership (integerShared κ) tid vs = shrIntOwnership κ tid vs
    rfl
  rw [box, shared] at extract
  have fromFrame := tctx_extract_hasty_further [] L p.toExpr (shrIntOwnership κ) frame extract
  let tail := endDeleteReturn p.toExpr k.toExpr (.var "result")
  have tailClosed : tail.Closed ["result"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["result"]) (by simp)
    have deleteClosed : (deleteExpr 1 p.toExpr).isClosed ["result"] = true := by
      have pClosed := closed_weaken _ p.closed (larger := ["result"]) (by simp)
      simpa [deleteExpr, deleteFn, Value.toExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
        Binder.names, Binder.name?, List.filterMap] using pClosed
    simpa [tail, endDeleteReturn, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap, deleteClosed] using kClosed
  change ⊢ typedBody [] L [ret] [frame, .hasty p.toExpr own]
    (.letIn (.named "result") (.read .na1 p.toExpr) tail)
  iapply type_deref_shr_int_extract [] L [ret] _ [frame, retained, blocked] κ alive p.toExpr
    (.named "result") tail tailClosed fromFrame
  iintro %v
  have fixed (w : Value) : w.toExpr.subst "result" v.toExpr = w.toExpr :=
    subst_eq_self_of_closed _ "result" v.toExpr w.closed (by simp)
  have bind : Expr.substBinder (.named "result") v.toExpr tail =
      endDeleteReturn p.toExpr k.toExpr v.toExpr := by
    simp [tail, endDeleteReturn, endLifetimeExpr, deleteExpr, Expr.letIn, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, fixed]
  isimp only [bind]
  exact end_and_delete κ parent z p k v frame

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
