module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient

open Iris Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]

def intLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

noncomputable def intField : PackedType GF :=
  packPointee (copyLayoutSharing intLayout) 1 intLayout.own_size

/-- The first variant is two integers around an empty field. The second
variant has no payload and carries two cells of padding. -/
noncomputable def aggregate : PackedType GF :=
  packedSum [packedProduct [intField, packedUnit, intField], packedUnit]

def copyAndFree (dst src k : Expr) : Expr :=
  .letIn .anon (memcpyExpr dst (.lit (.int 3)) src)
    (.letIn .anon (deleteExpr 3 dst) (.app k []))

def allocCopyFree (src k : Expr) : Expr :=
  .letIn (.named "destination") (newExpr 3) (copyAndFree (.var "destination") src k)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient
