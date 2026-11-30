module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointerClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Iris Iris.BI Lifetime Client

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Share an initialized outer box containing an owning pointer. Read its
pointer cell and then the inner integer, end the child lifetime and return
both blocks' original ownership and the frame to the continuation. -/
theorem nested_box_shared_read_end (κ parent : Lft) (p k : Value) (frame : TypeCtxEntry GF) :
    let own := boxOwnership 1 (boxOwnership 1 integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr own]
      (readNestedBox p.toExpr k.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.nested_box_shared_read_end κ parent p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
