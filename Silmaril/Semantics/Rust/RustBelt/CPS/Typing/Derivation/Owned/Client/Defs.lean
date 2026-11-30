module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- Allocate and initialize a tagged unit, move it into a larger sum as
the payload, and move that whole sum to a fresh destination. Free both
moved-from allocations and the destination before returning boxed unit. -/
def moveSumBody : Expr :=
  .letIn (.named "raw") (newExpr 1) <|
  .letIn (.named "source") (.var "raw") <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letIn (.named "tagged") (newExpr 2) <|
  .letIn .anon (sumMemcpyExpr 0 1 (.var "tagged") (.var "source")) <|
  .letIn .anon (deleteExpr 1 (.var "source")) <|
  .letIn (.named "destination") (newExpr 2) <|
  .letIn .anon (memcpyExpr (.var "destination") (.lit (.int 2)) (.var "tagged")) <|
  .letIn .anon (deleteExpr 2 (.var "tagged")) <|
  .letIn .anon (deleteExpr 2 (.var "destination")) <|
  .letIn (.named "result") (newExpr 0) <|
  .app (.var "return") [.var "result"]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
