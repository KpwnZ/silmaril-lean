module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.ShareClient

open Iris Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]

def offsetPath (base : Location) : Expr :=
  .binOp .offset (.lit (.loc base)) (.lit (.int 2))

/-- Frozen [`Endlft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L645-656)
is `Skip`, one beta step from a poison argument to poison. -/
def endMarker : Expr := .letIn .anon (.lit .poison) (.lit .poison)

def endThenReturn (k result : Expr) : Expr :=
  .letIn .anon endMarker (.app k [result])

noncomputable def returnAfterShare (parent : Lft) (p : Expr)
    (frame : TypeCtxEntry GF) (k : Value) : ContCtxEntry GF :=
  ⟨k, [(parent, [])], 1, fun args =>
    [.hasty p (uniqOwnership parent integerOwnership),
      .hasty args[0].toExpr integerOwnership, frame]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.ShareClient
