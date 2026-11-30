module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Variance.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.VarianceClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance

open Iris Iris.BI Lifetime Packed OwnedPointer.Client

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Borrow a box containing a parent-lifetime shared literal-integer reference.
Read the pointer through the converted shared view, then read the integer
through the shortened, widened reference. Ending the child returns the
original box and its exact freeability, alongside the result and frame. -/
theorem nested_shared_lifetime_read_end (parent : Lft) (fresh : AtomicLft) (n : Int) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let own := boxOwnership 1 (sharedRef parent (literalIntegerType n)).own
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr own]
      (readNestedBox p.toExpr k.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance.nested_shared_lifetime_read_end
    parent fresh n p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Variance
