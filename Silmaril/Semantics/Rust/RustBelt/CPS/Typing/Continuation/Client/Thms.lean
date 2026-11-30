module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ContinuationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The scope of the continuation definition ends the child and recovers
the blocked box. The continuation recurs with that box, deletes it, then
returns the frame at the parent lifetime context. -/
theorem recursive_continuation_delete (child parent : Lft) (p k : Value) (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 0, fun _ => [frame]⟩
    (⊢ typedBody [] [(child, [parent]), (parent, [])] [ret]
      [frame, .blocked p.toExpr child (boxOwnership 1 integerOwnership)] (recursiveDeleteExpr p k)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.recursive_continuation_delete child parent p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
