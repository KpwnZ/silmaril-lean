module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Write.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductClient

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow CPS.Typing.ProductClient
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem split_write_merge_delete (E : ExternalCtx) (L : LocalCtx) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame]⟩
    (⊢ typedBody E L [ret]
      [frame, .hasty p.toExpr (ownProductPointer 3 (packedProduct (beforeFields (GF := GF))))]
      (splitWriteMergeDelete p k)) := by
  let base := p.toExpr
  let field := productOffsetPath base 1
  let before := beforeFields (GF := GF)
  let after := afterFields (GF := GF)
  let inTy := packedSum [firstField (GF := GF)]
  let outTy := packedSum (targetVariants (GF := GF))
  let first : TypeCtxEntry GF := .hasty (productOffsetPath base 0) (ownProductPointer 3 firstField)
  let unit : TypeCtxEntry GF := .hasty field (ownProductPointer 3 packedUnit)
  let old : TypeCtxEntry GF := .hasty field (ownProductPointer 3 inTy)
  let new : TypeCtxEntry GF := .hasty field (ownProductPointer 3 outTy)
  let whole : TypeCtxEntry GF := .hasty base (ownProductPointer 3 (packedProduct before))
  let joined : TypeCtxEntry GF := .hasty base (ownProductPointer 3 (packedProduct after))
  let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame]⟩
  let jump := Expr.app k.toExpr []
  let tail := Expr.letIn .anon (deleteExpr 3 base) jump
  have closedJump : jump.Closed [] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using k.closed
  have closedTail : tail.Closed [] := by
    simp [tail, jump, base, deleteExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap, deleteFn.closed, p.closed, k.closed]
  have deleted : ⊢ typedBody E L [ret] [joined, frame] tail := by
    let own := (packedProduct after).own
    have sized : OwnershipHasSize own 3 := (packedProduct after).property.2.1
    have pointer : ownProductPointer 3 (packedProduct after) = boxOwnership 3 own := own_ptr_box 3 own
    change ⊢ typedBody E L [ret] [.hasty base (ownProductPointer 3 (packedProduct after)), frame] tail
    rw [pointer]
    exact (typed_body_jump E [ret] ret #v[] List.mem_cons_self).trans
      (type_delete E L [ret] _ [frame] 3 own sized base jump closedJump (List.Perm.refl _))
  have merge : TypeCtxExtractHasty E L base (ownProductPointer 3 (packedProduct after))
      [new, first, unit, frame] [frame] := by
    apply tctx_extract_merge_own_prod E L base 3 after _ [frame] (by simp [after, afterFields])
    refine ⟨[new, unit, frame], ?_, [new, frame], ?_, [frame], ?_, rfl⟩
    · exact tctx_extract_hasty_further E L _ _ new (tctx_extract_hasty_here_eq E L _ _ _ _ rfl)
    · exact tctx_extract_hasty_further E L _ _ new (tctx_extract_hasty_here_eq E L _ _ _ _ rfl)
    · exact tctx_extract_hasty_here_eq E L _ _ _ _ rfl
  have mergedBody := deleted.trans (typed_body_tctx_incl E L [ret] merge tail)
  have take : TypeCtxExtractHasty E L field (ownProductPointer 3 inTy)
      [first, unit, old, frame] [first, unit, frame] :=
    tctx_extract_hasty_further E L _ _ first
      (tctx_extract_hasty_further E L _ _ unit (tctx_extract_hasty_here_eq E L _ _ _ _ rfl))
  have write : ⊢ typedWrite E L (ownProductPointer 3 inTy) outTy.size outTy.own
      (ownProductPointer 3 outTy) := write_own E L 3 inTy outTy rfl
  have written := mergedBody.trans (type_sum_unit E L [ret] _ [first, unit, frame]
    1 targetVariants (ownProductPointer 3 inTy) (ownProductPointer 3 outTy) field tail
    closedTail (by decide) outTy rfl take rfl write)
  have split : TypeCtxIncl E L [frame, whole] [first, unit, old, frame] :=
    tctx_incl_trans E L (tctx_incl_perm E L (List.Perm.swap whole frame []))
      (tctx_incl_frame_r E L [frame] (tctx_split_own_prod E L base 3 before))
  exact written.trans (typed_body_tctx_incl E L [ret] split (splitWriteMergeDelete p k))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductClient
