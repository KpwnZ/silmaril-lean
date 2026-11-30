module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client

def endThenReturn (k result : Expr) : Expr :=
  .letIn .anon endLifetimeExpr (.app k [result])

def readIntegerThenEnd (p k : Expr) : Expr :=
  .letIn (.named "result") (.read .na1 p) (endThenReturn k (.var "result"))

def readNestedBox (p k : Expr) : Expr :=
  .letIn (.named "inner") (.read .na1 p) (readIntegerThenEnd (.var "inner") k)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Client
