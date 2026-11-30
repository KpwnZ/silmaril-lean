module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.ShareClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Lifetime ShareClient
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Reborrow a registered unique integer reference from behind a frame, read its
shared view through an offset path, then end the child lifetime. The continuation
requires the original unique borrow, loaded integer, frame and parent context.
The final step uses the blocked-head case of frozen
[`type_endlft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L164-175). -/
theorem share_read_end (κ parent : Lft) (base : Location) (frame : TypeCtxEntry GF) (k : Value) :
    let p := offsetPath base
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [returnAfterShare parent p frame k]
      [frame, .hasty p (uniqOwnership parent integerOwnership)]
      (.letIn (.named "value") (.read .na1 p) (endThenReturn k.toExpr (.var "value")))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.share_read_end κ parent base frame k

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
