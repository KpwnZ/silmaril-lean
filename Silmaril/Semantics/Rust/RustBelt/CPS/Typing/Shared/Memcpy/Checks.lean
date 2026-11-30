module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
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

private def pairLengthLayout : FracturedCopyLayout GF :=
  ⟨2, uninitOwnership 2, fun _ _ => .rfl, fun _ _ => by unfold uninitOwnership; infer_instance⟩

private def copyLifetimes (κDst κSrc : Lft) : LocalCtx := [(κDst, []), (κSrc, [])]

private def destinationPath (base : Location) : Expr :=
  .binOp .offset (.lit (.loc base)) (.lit (.int 1))

-- Both references are selected by their original paths and required by the
-- continuation after the loans return. The pointee type has two cells.
private theorem typed_uniq_memcpy_two_paths (κDst κSrc : Lft) (dst src : Location)
    (frame : TypeCtxEntry GF) (k : Value) :
    let L := copyLifetimes κDst κSrc
    let pDst := destinationPath dst
    let pSrc := offsetPath src
    let destination := TypeCtxEntry.hasty pDst (uniqOwnership κDst (uninitOwnership 2))
    let source := TypeCtxEntry.hasty pSrc (shrCopyOwnership κSrc (uninitOwnership 2))
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [destination, source, frame]⟩
    (⊢ typedBody [] L [ret] [frame, source, destination]
      (.letIn .anon (memcpyExpr pDst (.lit (.int 2)) pSrc) (.app k.toExpr []))) := by
  let L := copyLifetimes κDst κSrc
  let pDst := destinationPath dst
  let pSrc := offsetPath src
  let layout := pairLengthLayout (GF := GF)
  let ownDst := uniqOwnership κDst layout.own
  let ownSrc := shrCopyOwnership κSrc layout.own
  let destination := TypeCtxEntry.hasty pDst ownDst
  let source := TypeCtxEntry.hasty pSrc ownSrc
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [destination, source, frame]⟩
  let jump := Expr.app k.toExpr []
  change ⊢ typedBody [] L [ret] [frame, source, destination]
    (.letIn .anon (memcpyExpr pDst (.lit (.int layout.size)) pSrc) jump)
  have dstAlive : LocalLifetimeAlive (GF := GF) [] L κDst :=
    lctx_lft_alive_local [] L κDst [] (by simp [L, copyLifetimes]) (by simp)
  have srcAlive : LocalLifetimeAlive (GF := GF) [] L κSrc :=
    lctx_lft_alive_local [] L κSrc [] (by simp [L, copyLifetimes]) (by simp)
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
  iapply type_memcpy_uniq_shared_extract [] L [ret] [frame, source, destination] [frame]
    κDst κSrc layout dstAlive srcAlive layout.size rfl pDst pSrc jump closed extract
  exact typed_body_jump [] [ret] ret #v[] List.mem_cons_self

-- Register an actual destination containing zeroes and share the two
-- distinct source integers. Run the typed copy with the same size-two
-- pointee predicate for both. The close must return the destination borrow.
private theorem uniq_memcpy_registered_two_cells (κDst κSrc : Lft) (tid : NaInvPoolName)
    (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F) (dst src : Location) :
    let L := copyLifetimes κDst κSrc
    let pDst := destinationPath dst
    let pSrc := offsetPath src
    (⊢ lftCtx -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      (▷ mapstoVec (dst.shift 1) 1 [.lit (.int 0), .lit (.int 0)]) -∗
      (▷ mapstoVec (src.shift 3) 1 pairValues) -∗
      WP (memcpyExpr pDst (.lit (.int 2)) pSrc) @ F {{ w,
        ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
          typeCtxEntry tid (.hasty pDst (uniqOwnership κDst (uninitOwnership 2))) ∗
          typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κSrc (uninitOwnership 2))) }}) := by
  let L := copyLifetimes κDst κSrc
  let pDst := destinationPath dst
  let pSrc := offsetPath src
  let layout := pairLengthLayout (GF := GF)
  let d := dst.shift 1
  let s := src.shift 3
  change ⊢ lftCtx -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
    (▷ mapstoVec d 1 [.lit (.int 0), .lit (.int 0)]) -∗ (▷ mapstoVec s 1 pairValues) -∗
    WP (memcpyExpr pDst (.lit (.int layout.size)) pSrc) @ F {{ w,
      ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
        typeCtxEntry tid (.hasty pDst (uniqOwnership κDst layout.own)) ∗
        typeCtxEntry tid (.hasty pSrc (shrCopyOwnership κSrc layout.own)) }}
  have dstAlive : LocalLifetimeAlive (GF := GF) [] L κDst :=
    lctx_lft_alive_local [] L κDst [] (by simp [L, copyLifetimes]) (by simp)
  have srcAlive : LocalLifetimeAlive (GF := GF) [] L κSrc :=
    lctx_lft_alive_local [] L κSrc [] (by simp [L, copyLifetimes]) (by simp)
  have hLft : ↑lftN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left mask
  iintro #HLft Hpool HL HDst HSrc
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  iapply fupd_wp
  imod bor_create G.atomicName G.intersectionName κDst (ownedCells d layout.own tid) F hLft $$
    Hctx [HDst] with ⟨HDst, _⟩
  · inext
    iunfold ownedCells
    iexists [Value.lit (.int 0), .lit (.int 0)]
    iframe HDst
    isimp only [layout, pairLengthLayout, uninitOwnership]
    ipureintro
    rfl
  imod bor_create G.atomicName G.intersectionName κSrc (ownedCells s layout.own tid) F hLft $$
    Hctx [HSrc] with ⟨HSrc, _⟩
  · inext
    iunfold ownedCells
    iexists pairValues
    iframe HSrc
    isimp only [layout, pairLengthLayout, uninitOwnership]
    ipureintro
    rfl
  imod srcAlive F qL hLft $$ HE HL with ⟨%q, Htok, Hreturn⟩
  imod copy_layout_share layout κSrc tid s q F hLft $$ HLft HSrc Htok with ⟨HSrc, Htok⟩
  imod Hreturn $$ Htok with HL
  imodintro
  have dstEntry := (tctx_hasty_val' tid pDst (.lit (.loc d)) (uniqOwnership κDst layout.own) rfl).mpr
  have srcEntry := (tctx_hasty_val' tid pSrc (.lit (.loc s)) (shrCopyOwnership κSrc layout.own) rfl).mpr
  iapply type_memcpy_iris_uniq_shared [] L κDst κSrc layout dstAlive srcAlive tid qL F mask
    layout.size rfl pDst pSrc $$ HLft HE Hpool HL [HDst] [HSrc]
  · iapply dstEntry
    iunfold uniqOwnership
    iexact HDst
  · iapply srcEntry
    iunfold shrCopyOwnership
    iexact HSrc

-- The size-one components of frozen product2 own their heap cells and
-- freeability. Moving the pair must transfer both boxes to the destination.
private noncomputable def intBoxPair : Ownership GF := fun tid vs =>
  iprop(∃ a b : Value, ⌜vs = [a, b]⌝ ∗
    boxOwnership 1 integerOwnership tid [a] ∗ boxOwnership 1 integerOwnership tid [b])

private theorem int_box_pair_size : OwnershipHasSize (intBoxPair (GF := GF)) 2 := by
  intro tid vs
  iunfold intBoxPair
  iintro ⟨%a, %b, %eq, _, _⟩
  subst vs
  ipureintro
  rfl

private theorem typed_memcpy_move_box_pair (L : LocalCtx) (dst src : Location)
    (frame : TypeCtxEntry GF) (k : Value) :
    let pDst := destinationPath dst
    let pSrc := offsetPath src
    let empty := boxOwnership 2 (uninitOwnership 2)
    let full := boxOwnership 2 intBoxPair
    let destination := TypeCtxEntry.hasty pDst empty
    let source := TypeCtxEntry.hasty pSrc full
    let ret : ContCtxEntry GF :=
      ⟨k, L, 0, fun _ => [.hasty pDst full, .hasty pSrc empty, frame]⟩
    (⊢ typedBody [] L [ret] [frame, source, destination]
      (.letIn .anon (memcpyExpr pDst (.lit (.int 2)) pSrc) (.app k.toExpr []))) := by
  let pDst := destinationPath dst
  let pSrc := offsetPath src
  let empty := boxOwnership 2 (uninitOwnership (GF := GF) 2)
  let full := boxOwnership 2 (intBoxPair (GF := GF))
  let destination := TypeCtxEntry.hasty pDst empty
  let source := TypeCtxEntry.hasty pSrc full
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [.hasty pDst full, .hasty pSrc empty, frame]⟩
  let jump := Expr.app k.toExpr []
  change ⊢ typedBody [] L [ret] [frame, source, destination]
    (.letIn .anon (memcpyExpr pDst (.lit (.int 2)) pSrc) jump)
  have closed : jump.Closed [] := by
    change (k.toExpr.isClosed [] && true) = true
    simpa using k.closed
  have takeDst : TypeCtxExtractHasty [] L pDst empty [frame, source, destination] [frame, source] :=
    tctx_extract_hasty_further [] L pDst empty frame
      (tctx_extract_hasty_further [] L pDst empty source
        (tctx_extract_hasty_here_eq [] L pDst pDst empty [] rfl))
  have takeSrc : TypeCtxExtractHasty [] L pSrc full [frame, source] [frame] :=
    tctx_extract_hasty_further [] L pSrc full frame
      (tctx_extract_hasty_here_eq [] L pSrc pSrc full [] rfl)
  have extract : TypeCtxExtractCtx [] L [destination, source] [frame, source, destination] [frame] :=
    tctx_extract_ctx_hasty [] L pDst empty takeDst
      (tctx_extract_ctx_hasty [] L pSrc full takeSrc (tctx_extract_ctx_nil [] L [frame]))
  have sized : OwnershipHasSize (uninitOwnership (GF := GF) 2) 2 := fun _ _ => .rfl
  iapply type_memcpy_extract [] L [ret] [frame, source, destination] [frame]
    2 intBoxPair empty full full empty int_box_pair_size
    (write_box [] L 2 (uninitOwnership 2) intBoxPair sized int_box_pair_size)
    (read_box_move [] L 2 intBoxPair int_box_pair_size) 2 rfl pDst pSrc jump closed extract
  exact typed_body_jump [] [ret] ret #v[] List.mem_cons_self

private def moveThenDelete (dst src : Expr) (k : Value) : Expr :=
  .letIn .anon (memcpyExpr dst (.lit (.int 2)) src)
    (.letIn .anon (deleteExpr 2 src) (.app k.toExpr [dst]))

-- The frozen letalloc expansion allocates two poison cells, moves the
-- owning pair, then frees the source's now-uninitialized storage. The
-- jump needs both nested box resources at the fresh destination.
private theorem typed_alloc_move_delete_box_pair (L : LocalCtx) (src : Location)
    (frame : TypeCtxEntry GF) (k : Value) :
    let pSrc := offsetPath src
    let full := boxOwnership 2 intBoxPair
    let ret : ContCtxEntry GF :=
      ⟨k, L, 1, fun args => [.hasty args[0].toExpr full, frame]⟩
    (⊢ typedBody [] L [ret] [frame, .hasty pSrc full]
      (.letIn (.named "dst") (newExpr 2) (moveThenDelete (.var "dst") pSrc k))) := by
  let pSrc := offsetPath src
  let empty := boxOwnership 2 (uninitOwnership (GF := GF) 2)
  let full := boxOwnership 2 (intBoxPair (GF := GF))
  let source := TypeCtxEntry.hasty pSrc full
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => [.hasty args[0].toExpr full, frame]⟩
  change ⊢ typedBody [] L [ret] [frame, source]
    (.letIn (.named "dst") (newExpr 2) (moveThenDelete (.var "dst") pSrc k))
  have closedMove : (moveThenDelete (.var "dst") pSrc k).Closed ["dst"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["dst"]) (by simp)
    simpa [moveThenDelete, pSrc, offsetPath, memcpyExpr, memcpyFn, deleteExpr, deleteFn,
      Value.toExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using kClosed
  iapply type_new [] L [ret] [frame, source] (.named "dst") 2
    (moveThenDelete (.var "dst") pSrc k) closedMove (by decide)
  iintro %v
  have fixed (w : Value) : w.toExpr.subst "dst" v.toExpr = w.toExpr :=
    subst_eq_self_of_closed _ "dst" v.toExpr w.closed (by simp)
  have bindDst :
      Expr.substBinder (.named "dst") v.toExpr (moveThenDelete (.var "dst") pSrc k) =
        moveThenDelete v.toExpr pSrc k := by
    simp [moveThenDelete, pSrc, offsetPath, memcpyExpr, deleteExpr, Expr.letIn, Expr.substBinder,
      Expr.subst, Expr.substEach, Binder.names, Binder.name?, fixed]
  have allocatedSize : (2 : Int).toNat = 2 := rfl
  isimp only [bindDst, allocatedSize]
  let jump := Expr.app k.toExpr [v.toExpr]
  let cleanup := Expr.letIn .anon (deleteExpr 2 pSrc) jump
  have closedJump : jump.Closed [] := by
    change (k.toExpr.isClosed [] && (v.toExpr.isClosed [] && true)) = true
    simp [k.closed, v.closed]
  have closedCleanup : cleanup.Closed [] := by
    simpa [cleanup, pSrc, offsetPath, deleteExpr, deleteFn, Value.toExpr, Expr.letIn,
      Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap]
      using closedJump
  let destination := TypeCtxEntry.hasty v.toExpr empty
  have takeDst : TypeCtxExtractHasty [] L v.toExpr empty [destination, frame, source] [frame, source] :=
    tctx_extract_hasty_here_eq [] L v.toExpr v.toExpr empty [frame, source] rfl
  have takeSrc : TypeCtxExtractHasty [] L pSrc full [frame, source] [frame] :=
    tctx_extract_hasty_further [] L pSrc full frame
      (tctx_extract_hasty_here_eq [] L pSrc pSrc full [] rfl)
  have extract : TypeCtxExtractCtx [] L [destination, source] [destination, frame, source] [frame] :=
    tctx_extract_ctx_hasty [] L v.toExpr empty takeDst
      (tctx_extract_ctx_hasty [] L pSrc full takeSrc (tctx_extract_ctx_nil [] L [frame]))
  have sized := uninit_ownership_has_size (GF := GF) 2
  iunfold moveThenDelete
  iapply type_memcpy_extract [] L [ret] [destination, frame, source] [frame]
    2 intBoxPair empty full full empty int_box_pair_size
    (write_box [] L 2 (uninitOwnership 2) intBoxPair sized int_box_pair_size)
    (read_box_move [] L 2 intBoxPair int_box_pair_size) 2 rfl v.toExpr pSrc cleanup
    closedCleanup extract
  let updated := TypeCtxEntry.hasty v.toExpr full
  let moved := TypeCtxEntry.hasty pSrc empty
  have removeSource : [updated, moved, frame].Perm [moved, updated, frame] :=
    List.Perm.swap moved updated [frame]
  iapply type_delete [] L [ret] [updated, moved, frame] [updated, frame]
    2 (uninitOwnership 2) sized pSrc jump closedJump removeSource
  exact typed_body_jump [] [ret] ret (Vector.singleton v) List.mem_cons_self

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
