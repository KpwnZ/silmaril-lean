module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem sum_memcpy_then_case (E : ExternalCtx) (L : LocalCtx) (dst src split whole : Value)
    (frame : TypeCtxEntry GF) :
    let types := sumCopyVariants (GF := GF)
    let payload := sumCopyPayload (GF := GF)
    let sum := packedSum types
    let sourceAfter := TypeCtxEntry.hasty src.toExpr (boxOwnership 2 (uninitOwnership 2))
    let onSplit : ContCtxEntry GF := ⟨split, L, 0, fun _ =>
      ownedSumParts dst.toExpr 4 types payload [sourceAfter, frame]⟩
    let onWhole : ContCtxEntry GF := ⟨whole, L, 0, fun _ =>
      [.hasty dst.toExpr (ownPtrOwnership 4 4 sum.own), sourceAfter, frame]⟩
    (⊢ typedBody E L [onSplit, onWhole]
      [frame, .hasty dst.toExpr (boxOwnership 4 (uninitOwnership 4)),
        .hasty src.toExpr (boxOwnership 2 payload.own)]
      (sumCopyThenCase dst src split whole)) := by
  let types := sumCopyVariants (GF := GF)
  let payload := sumCopyPayload (GF := GF)
  let sum := packedSum types
  let dstIn := boxOwnership 4 (uninitOwnership (GF := GF) 4)
  let srcIn := boxOwnership 2 payload.own
  let dstOut := boxOwnership 4 sum.own
  let srcOut := boxOwnership 2 (uninitOwnership (GF := GF) 2)
  let rest := [TypeCtxEntry.hasty src.toExpr srcOut, frame]
  let onSplit : ContCtxEntry GF := ⟨split, L, 0, fun _ =>
    ownedSumParts dst.toExpr 4 types payload rest⟩
  let onWhole : ContCtxEntry GF := ⟨whole, L, 0, fun _ =>
    .hasty dst.toExpr (ownPtrOwnership 4 4 sum.own) :: rest⟩
  let C := [onSplit, onWhole]
  let branches := sumCopyBranches split whole
  let tail := Expr.case (.read .na1 dst.toExpr) branches
  have closedTail : tail.Closed [] := by
    simp [tail, branches, sumCopyBranches, Expr.Closed, Expr.isClosed, Expr.areClosed,
      dst.closed, split.closed, whole.closed]
  have write : ⊢ typedWrite E L dstIn sum.size sum.own dstOut :=
    write_box E L 4 _ _ (uninit_ownership_has_size 4) sum.property.2.1
  have read : ⊢ typedRead E L srcIn payload.own srcOut :=
    read_box_move E L 2 payload.own payload.property.2.1
  have extract : TypeCtxExtractCtx E L [.hasty dst.toExpr dstIn, .hasty src.toExpr srcIn]
      [frame, .hasty dst.toExpr dstIn, .hasty src.toExpr srcIn] [frame] :=
    tctx_extract_ctx_perm E L (by
      let d : TypeCtxEntry GF := .hasty dst.toExpr dstIn
      let s : TypeCtxEntry GF := .hasty src.toExpr srcIn
      exact (List.Perm.swap d frame [s]).trans ((List.Perm.swap s frame []).cons d))
  have splitTyped : ⊢ typedBody E L C (ownedSumParts dst.toExpr 4 types payload rest)
      (.app split.toExpr []) :=
    typed_body_jump E C onSplit #v[] List.mem_cons_self
  have wholeTyped : ⊢ typedBody E L C (.hasty dst.toExpr (ownPtrOwnership 4 4 sum.own) :: rest)
      (.app whole.toExpr []) :=
    typed_body_jump E C onWhole #v[] (List.mem_cons_of_mem _ List.mem_cons_self)
  have checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (ownedSumParts dst.toExpr 4 types ty rest) e) ∨
      (⊢ typedBody E L C (.hasty dst.toExpr (ownPtrOwnership 4 sum.size sum.own) :: rest) e))
      types branches :=
    .cons (Or.inr wholeTyped) (.cons (Or.inl splitTyped) (.cons (Or.inr wholeTyped) .nil))
  have matched : ⊢ typedBody E L C (.hasty dst.toExpr dstOut :: rest) tail := by
    dsimp only [dstOut]
    rw [← own_ptr_box]
    exact type_case_own' E L C rest dst.toExpr 4 types branches checked
  exact matched.trans (type_sum_memcpy E L C _ [frame] 1 types payload dstIn dstOut srcIn srcOut
    dst.toExpr src.toExpr tail 2 closedTail (by decide) sum rfl extract rfl write read rfl)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
