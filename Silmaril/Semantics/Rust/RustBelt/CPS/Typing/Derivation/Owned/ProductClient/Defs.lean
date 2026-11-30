module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient

def tagged : Layout := .sum [.unit]

def fields : List Layout := [.unit, tagged]

def variants : List Layout := [.product fields]

def cleanup (p : Expr) : Expr :=
  .letIn .anon (deleteExpr 2 p) <|
  .letIn .anon (deleteExpr 1 (.var "frame")) <|
  .letIn (.named "result") (newExpr 0) (.app (.var "return") [.var "result"])

/-- The outer case exposes its packed product. The second case reads the
tagged field after the leading zero-width field, at outer offset one. -/
def inspect (p : Expr) : Expr :=
  .case (.read .na1 p)
    [.case (.read .na1 (productOffsetPath (sumPayloadPath p) 0)) [cleanup p]]

/-- Initialize the product's nonempty field, move the product into a sum,
and keep a separate allocation live across both case steps. -/
def productCaseBody : Expr :=
  .letIn (.named "frame") (newExpr 1) <|
  .letIn (.named "source") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letIn (.named "outer") (newExpr 2) <|
  .letIn .anon (sumMemcpyExpr 0 1 (.var "outer") (.var "source")) <|
  .letIn .anon (deleteExpr 1 (.var "source")) (inspect (.var "outer"))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProductClient
