module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen `unit` is the empty product, with empty value ownership and trivial sharing. -/
noncomputable def packedUnit : PackedType GF :=
  packPointee
    { own := unitOwnership
      shared := fun _ _ _ => iprop(True)
      shared_persistent := fun _ _ _ => inferInstance
      share := fun _ _ _ _ _ _ => by iintro _ _ Htok; imodintro; iframe Htok
      shorten := fun _ _ _ _ => by iintro _ _; itrivial }
    0 (by intro tid vs; iunfold unitOwnership; iintro %eq; ipureintro; simp [eq])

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
