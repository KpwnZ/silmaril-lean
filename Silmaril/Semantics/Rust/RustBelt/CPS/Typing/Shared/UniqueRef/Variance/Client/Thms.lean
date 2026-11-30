module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRefVarianceClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Iris Iris.BI Lifetime OwnedPointer.Client

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Shorten an existing registered integer borrow to the child intersection,
read it and pass the closed shorter reference and original frame to the continuation. -/
theorem shortened_unique_integer_read (parent : Lft) (fresh : AtomicLft) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
      [.hasty p.toExpr (uniqOwnership κ integerOwnership), .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] L [ret] [frame, .hasty p.toExpr (uniqOwnership parent integerOwnership)]
      (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"]))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.shortened_unique_integer_read parent fresh p k frame

/-- Use the shortened unique-reference type in a shared view of the outer box.
After both reads, end the child lifetime and recover the original outer owner
with its registered parent-lifetime unique reference and freeability. -/
theorem nested_unique_lifetime_read_end (parent : Lft) (fresh : AtomicLft) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let κ := lft_intersect parent ({fresh} : Lft)
    let own := boxOwnership 1 (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [.hasty p.toExpr own, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(κ, [parent]), (parent, [])] [ret] [frame, .hasty p.toExpr own]
      (readNestedBox p.toExpr k.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.nested_unique_lifetime_read_end parent fresh p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
