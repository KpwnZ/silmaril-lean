module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

/-- The source's unit injection writes only the tag. -/
def sumUnitExpr (tag : Int) (dst : Expr) : Expr :=
  .write .na1 dst (.lit (.int tag))

/-- Write the tag, then evaluate the destination offset and store the value. -/
def sumAssignExpr (tag : Int) (dst src : Expr) : Expr :=
  .letIn .anon (sumUnitExpr tag dst) (.write .na1 (sumPayloadPath dst) src)

/-- Write the tag, then use the source's recursive memcpy for the payload. -/
def sumMemcpyExpr (tag size : Int) (dst src : Expr) : Expr :=
  .letIn .anon (sumUnitExpr tag dst) (memcpyExpr (sumPayloadPath dst) (.lit (.int size)) src)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
