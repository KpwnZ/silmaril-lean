module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtractClient

open Iris Iris.BI

variable {GF : BundledGFunctors}
local bi (IProp GF)

/-- The initialized singleton payload of the source box. -/
def integerLiteralOwnership (z : Int) : Ownership GF := fun _ vs => iprop(⌜vs = [.lit (.int z)]⌝)

def endDeleteReturn (p k result : Expr) : Expr :=
  .letIn .anon endLifetimeExpr (.letIn .anon (deleteExpr 1 p) (.app k [result]))

def readEndDelete (p k : Expr) : Expr :=
  .letIn (.named "result") (.read .na1 p) (endDeleteReturn p k (.var "result"))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtractClient
