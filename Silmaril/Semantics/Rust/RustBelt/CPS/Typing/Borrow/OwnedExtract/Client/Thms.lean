module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtractClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Lifetime OwnedExtractClient

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Share an initialized box of a specific integer, read through its widened
shared view, then end the child lifetime and delete the recovered source-type
box. The continuation receives the loaded integer and the original frame. -/
theorem borrow_share_read_end_delete (κ parent : Lft) (z : Int) (p k : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret]
      [frame, .hasty p.toExpr (boxOwnership 1 (integerLiteralOwnership z))]
      (readEndDelete p.toExpr k.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.borrow_share_read_end_delete κ parent z p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
