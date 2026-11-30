module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

def deleteContinuationBody (k : Value) : Expr :=
  .case (.var "again")
    [.letIn .anon (deleteExpr 1 (.var "box")) (.app k.toExpr []),
      .app (.var "loop") [.var "box", .lit (.int 0)]]

/-- End the borrow of the box before jumping to the local continuation.
The first invocation recurs once and the second deletes the box. -/
def recursiveDeleteExpr (p k : Value) : Expr :=
  .letCont (.named "loop") [.named "box", .named "again"] (deleteContinuationBody k)
    (.letIn .anon endLifetimeExpr (.app (.var "loop") [p.toExpr, .lit (.int 1)]))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
