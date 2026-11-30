module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

/-- The frozen sum payload starts one cell after the tag. -/
def sumPayloadPath (p : Expr) : Expr := .binOp .offset p (.lit (.int 1))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
