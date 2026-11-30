module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRefReborrowClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Write through the reborrow at an equivalent packed integer type, end the
child, then read through the recovered parent. The continuation receives the
parent reference, loaded integer, frame, and parent lifetime context. -/
theorem reborrow_write_end_read (parent : Lft) (fresh : AtomicLft) (p rhs k : Value)
    (frame : TypeCtxEntry GF) :
    let child := lft_intersect parent ({fresh} : Lft)
    let original := TypeCtxEntry.hasty p.toExpr (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [original, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(child, [parent]), (parent, [])] [ret]
      [frame, original, .hasty rhs.toExpr integerOwnership]
      (.letIn .anon (.write .na1 p.toExpr rhs.toExpr)
        (.letIn .anon endLifetimeExpr
          (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"]))))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.reborrow_write_end_read
    parent fresh p rhs k frame

/-- Begin the child scope, write the integer literal through its reborrow,
end the scope and read through the recovered parent. The frame can be empty;
the literal supplies the write operand without an extra input entry. -/
theorem newlft_reborrow_write_end_read (parent : Lft) (p k : Value) (n : Int)
    (frame : TypeCtx GF) :
    let original := TypeCtxEntry.hasty p.toExpr (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [original, .hasty args[0].toExpr integerOwnership] ++ frame⟩
    (⊢ typedBody [] [(parent, [])] [ret] (frame ++ [original])
      (.letIn .anon newLifetimeExpr
        (.letIn .anon (.write .na1 p.toExpr (.lit (.int n)))
          (.letIn .anon endLifetimeExpr
            (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"])))))) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.newlft_reborrow_write_end_read
    parent p k n frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
