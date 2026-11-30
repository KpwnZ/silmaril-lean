module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.EndLifetimeClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Register two integer box borrows. End their scope and pass both recovered
owners to the continuation with the live frame, the unrelated blocked entry
and the original parent context. -/
theorem end_two_integer_borrows (κ unrelated : Lft) (different : unrelated ≠ κ)
    (parents : List Lft) (L : LocalCtx) (live left held right k : Value) (frameOwn : Ownership GF) :
    let own := boxOwnership 1 integerOwnership
    let frame := TypeCtxEntry.hasty live.toExpr frameOwn
    let heldEntry := TypeCtxEntry.blocked held.toExpr unrelated own
    let ret : ContCtxEntry GF := ⟨k, L, 2, fun args =>
      [frame, .hasty args[0].toExpr own, heldEntry, .hasty args[1].toExpr own]⟩
    (⊢ typedBody [] ((κ, parents) :: L) [ret] [frame, .hasty left.toExpr own, heldEntry, .hasty right.toExpr own]
      (.letIn .anon endLifetimeExpr (.app k.toExpr [left.toExpr, right.toExpr]))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.end_two_integer_borrows
    κ unrelated different parents L live left held right k frameOwn

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
