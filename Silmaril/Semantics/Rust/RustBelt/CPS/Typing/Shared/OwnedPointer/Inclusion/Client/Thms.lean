module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointerInclusionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Iris Iris.BI Lifetime Client Borrow.OwnedExtractClient

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Widen the literal integer type through a shared view of an owning pointer.
Read both cells, end the child lifetime and convert the recovered nested owner
to the wider box type. The continuation needs both boxes and the frame. -/
theorem nested_box_subtype_read_end (κ parent : Lft) (z : Int) (p k : Value) (frame : TypeCtxEntry GF) :
    let original := boxOwnership 1 (boxOwnership 1 (integerLiteralOwnership z))
    let widened := boxOwnership 1 (boxOwnership 1 integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr widened, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr original]
      (readNestedBox p.toExpr k.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.nested_box_subtype_read_end κ parent z p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
