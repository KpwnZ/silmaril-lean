module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

/-- The callee receives and returns a one-cell tagged unit box. -/
def moveBoxSignature : FunctionSignature 1 :=
  ⟨#v[.sum [.unit]], .sum [.unit]⟩

/-- Move the input to fresh storage and free the moved-from allocation. -/
def moveBoxFunctionBody : Expr :=
  .letIn (.named "moved") (newExpr 1) <|
  .letIn .anon (memcpyExpr (.var "moved") (.lit (.int 1)) (.var "input")) <|
  .letIn .anon (deleteExpr 1 (.var "input")) <|
  .app (.var "calleeReturn") [.var "moved"]

/-- The frozen result continuation receives the callee's box and captures
the separate caller allocation. It ends the restored child lifetime and frees both boxes. -/
def ordinaryCallBody : Expr :=
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "arg")) <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "moveBox") (.recursive .anon [.named "calleeReturn", .named "input"] moveBoxFunctionBody) <|
  .letIn .anon newLifetimeExpr <|
  Typing.letCall (.var "moveBox") [.var "arg"] (.named "result") <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
