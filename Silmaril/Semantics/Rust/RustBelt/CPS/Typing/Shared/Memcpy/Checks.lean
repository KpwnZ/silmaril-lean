module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def pairValues : List Value := [.lit (.int 17), .lit (.int (-9))]

private def pairOwnership : Ownership GF :=
  fun _ vs => iprop(⌜vs = pairValues⌝)

omit [TypeG GF] in
private theorem pair_size : OwnershipHasSize (pairOwnership (GF := GF)) 2 := by
  intro tid vs
  iunfold pairOwnership
  iintro %h
  subst vs
  ipureintro
  rfl

private def pairLayout : FracturedCopyLayout GF :=
  ⟨2, pairOwnership, pair_size, fun _ _ => by unfold pairOwnership; infer_instance⟩

private def offsetPath (base : Location) : Expr :=
  .binOp .offset (.lit (.loc base)) (.lit (.int 3))

-- The expression returns poison as in the source. The two distinct values
-- are returned as destination cells after the entire source loan closes.
private theorem shared_memcpy_two_cells (κ parent : Lft) (tid : NaInvPoolName)
    (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F) (dst base : Location) :
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    let p := offsetPath base
    let ref := TypeCtxEntry.hasty p (shrCopyOwnership κ pairOwnership)
    (⊢ lftCtx -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid ref -∗ mapstoVec dst 1 [.lit .poison, .lit .poison] -∗
        WP (memcpyExpr (.lit (.loc dst)) (.lit (.int 2)) p) @ F {{ v,
          ⌜v = .lit .poison⌝ ∗ mapstoVec dst 1 [.lit (.int 17), .lit (.int (-9))] ∗
            NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗ typeCtxEntry tid ref }}) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let p := offsetPath base
  let layout := pairLayout (GF := GF)
  let ref := TypeCtxEntry.hasty p (shrCopyOwnership κ layout.own)
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  change ⊢ lftCtx -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
    typeCtxEntry tid ref -∗ mapstoVec dst 1 [.lit .poison, .lit .poison] -∗
      WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) p) @ F {{ v,
        ⌜v = .lit .poison⌝ ∗ mapstoVec dst 1 [.lit (.int 17), .lit (.int (-9))] ∗
          NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗ typeCtxEntry tid ref }}
  iintro #HLft Hpool HL Href Hdst
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  ihave Hcopy := wp_memcpy_from_shared [] L κ layout alive tid qL F mask
    p dst [.lit .poison, .lit .poison] rfl $$ HLft HE Hpool HL Href Hdst
  iapply wp_wand $$ Hcopy
  iintro %v ⟨%poison, Hdst, Hpool, HL, Href⟩
  iunfold ownedCells at Hdst
  icases Hdst with ⟨%vs, Hdst, Hown⟩
  isimp only [layout, pairLayout] at Hown
  iunfold pairOwnership at Hown
  icases Hown with %eq
  subst vs
  isimp only [pairValues] at Hdst
  iframe %poison Hdst Hpool HL Href

-- Both operands are paths. Extraction finds the destination behind the
-- source and a frame. The jump requires the retyped box and retained source.
private theorem typed_memcpy_two_paths (κ parent : Lft) (dst src : Location)
    (frame : TypeCtxEntry GF) (k : Value) :
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    let pDst := Expr.binOp .offset (.lit (.loc dst)) (.lit (.int 1))
    let pSrc := offsetPath src
    let source := TypeCtxEntry.hasty pSrc (shrCopyOwnership κ pairOwnership)
    let destination := TypeCtxEntry.hasty pDst (boxOwnership 2 (uninitOwnership 2))
    let updated := TypeCtxEntry.hasty pDst (boxOwnership 2 pairOwnership)
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [updated, source, frame]⟩
    (⊢ typedBody [] L [ret] [frame, source, destination]
      (.letIn .anon (memcpyExpr pDst (.lit (.int 2)) pSrc) (.app k.toExpr []))) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let pDst := Expr.binOp .offset (.lit (.loc dst)) (.lit (.int 1))
  let pSrc := offsetPath src
  let layout := pairLayout (GF := GF)
  let before := uninitOwnership (GF := GF) layout.size
  let ownDst := boxOwnership layout.size before
  let ownSrc := shrCopyOwnership κ layout.own
  let destination := TypeCtxEntry.hasty pDst ownDst
  let source := TypeCtxEntry.hasty pSrc ownSrc
  let updated := TypeCtxEntry.hasty pDst (boxOwnership layout.size layout.own)
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [updated, source, frame]⟩
  let jump := Expr.app k.toExpr []
  change ⊢ typedBody [] L [ret] [frame, source, destination]
    (.letIn .anon (memcpyExpr pDst (.lit (.int layout.size)) pSrc) jump)
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  have sized : OwnershipHasSize before layout.size := fun _ _ => .rfl
  have closed : jump.Closed [] := by
    change (k.toExpr.isClosed [] && true) = true
    simpa using k.closed
  have takeDst : TypeCtxExtractHasty [] L pDst ownDst [frame, source, destination] [frame, source] :=
    tctx_extract_hasty_further [] L pDst ownDst frame
      (tctx_extract_hasty_further [] L pDst ownDst source
        (tctx_extract_hasty_here_eq [] L pDst pDst ownDst [] rfl))
  have takeSrc : TypeCtxExtractHasty [] L pSrc ownSrc [frame, source] [frame] :=
    tctx_extract_hasty_further [] L pSrc ownSrc frame
      (tctx_extract_hasty_here_eq [] L pSrc pSrc ownSrc [] rfl)
  have extract : TypeCtxExtractCtx [] L [destination, source] [frame, source, destination] [frame] :=
    tctx_extract_ctx_hasty [] L pDst ownDst takeDst
      (tctx_extract_ctx_hasty [] L pSrc ownSrc takeSrc (tctx_extract_ctx_nil [] L [frame]))
  iapply type_memcpy_box_shared_extract [] L [ret] [frame, source, destination] [frame]
    κ layout before sized alive layout.size rfl pDst pSrc jump closed extract
  exact typed_body_jump [] [ret] ret #v[] List.mem_cons_self

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
