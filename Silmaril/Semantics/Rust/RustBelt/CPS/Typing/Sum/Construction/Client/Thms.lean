module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumConstructionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Move a two-cell payload into an uninitialized box and case on the result.
The selected branch requires the tag, payload, and nonempty padding in its
continuation. The moved-from source remains a freeable uninitialized box. -/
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
      (sumCopyThenCase dst src split whole)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.sum_memcpy_then_case E L dst src split whole frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
