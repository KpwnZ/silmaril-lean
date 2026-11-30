module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

/-- Frozen [`Newlft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L645-656)
is the poison literal. Sequencing it executes the enclosing anonymous CPS application. -/
def newLifetimeExpr : Expr := .lit .poison

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
