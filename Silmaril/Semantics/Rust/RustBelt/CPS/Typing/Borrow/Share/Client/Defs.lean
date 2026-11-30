module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.ShareClient

open Iris Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]

def offsetPath (base : Location) : Expr :=
  .binOp .offset (.lit (.loc base)) (.lit (.int 2))

/-- The frozen end-of-lifetime marker used by the sharing client. -/
def endMarker : Expr := endLifetimeExpr

def endThenReturn (k result : Expr) : Expr :=
  .letIn .anon endMarker (.app k [result])

noncomputable def returnAfterShare (parent : Lft) (p : Expr)
    (frame : TypeCtxEntry GF) (k : Value) : ContCtxEntry GF :=
  ⟨k, [(parent, [])], 1, fun args =>
    [.hasty p (uniqOwnership parent integerOwnership),
      .hasty args[0].toExpr integerOwnership, frame]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.ShareClient
