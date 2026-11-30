module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- End the borrow, then free the recovered box and the separate allocation. -/
def borrowedBoxCleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "owner")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "result") (newExpr 0) <|
  .app (.var "return") [.var "result"]

/-- Initialize the box before borrowing it, then read its tag through the
unique reference. The separate two-cell allocation frames the loan. -/
def borrowedBoxBody : Expr :=
  .letIn (.named "owner") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn .anon newLifetimeExpr <|
  .case (.read .na1 (.var "owner")) [borrowedBoxCleanup]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
