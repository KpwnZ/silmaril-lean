module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

/-- Instantiate a continuation body by the frozen right-fold `subst_v`.
The vector arities ensure that `substValues` succeeds. -/
def continuationBody {n : Nat} (name : Binder) (params : Vector Binder n)
    (body : Expr) (k : Value) (args : Vector Value n) : Expr :=
  (body.substValues (name :: params.toList) (k :: args.toList)).getD body

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
