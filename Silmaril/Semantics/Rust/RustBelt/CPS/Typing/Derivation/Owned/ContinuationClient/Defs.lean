module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- Initialize a tagged unit and pass its one-cell box to a local continuation.
The enclosing body frees the unrelated frame before the jump. The continuation
deletes its argument and returns a boxed unit through the captured return value. -/
def localJumpBody : Expr :=
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "source") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letCont (.named "consume") [.named "arg"]
    (.letIn .anon (deleteExpr 1 (.var "arg")) <|
      .letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"])
    (.letIn .anon (deleteExpr 2 (.var "frame")) <|
      .letIn (.named "passed") (.var "source") <|
      .app (.var "consume") [.var "passed"])

/-- Pass two differently sized allocations in call order. The continuation
deletes the second input first, then the first, and uses its captured return. -/
def twoArgumentJumpBody : Expr :=
  .letIn (.named "source") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "source")) <|
  .letIn (.named "wide") (newExpr 2) <|
  .letCont (.named "consume") [.named "smallArg", .named "wideArg"]
    (.letIn .anon (deleteExpr 2 (.var "wideArg")) <|
      .letIn .anon (deleteExpr 1 (.var "smallArg")) <|
      .letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"])
    (.app (.var "consume") [.var "source", .var "wide"])

/-- A nullary local continuation receives an empty type context. -/
def zeroArgumentJumpBody : Expr :=
  .letCont (.named "finish") []
    (.letIn (.named "result") (newExpr 0) <|
      .app (.var "return") [.var "result"])
    (.app (.var "finish") [])

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
