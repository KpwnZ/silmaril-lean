module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductClient

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- A one-cell tagged unit. -/
noncomputable def firstField : PackedType GF := packedSum [packedUnit]

/-- The third field has width two. The assignment changes its tag from zero to one. -/
noncomputable def targetVariants : List (PackedType GF) := [firstField, packedUnit]

noncomputable def beforeFields : List (PackedType GF) :=
  [firstField, packedUnit, packedSum [firstField]]

noncomputable def afterFields : List (PackedType GF) :=
  [firstField, packedUnit, packedSum targetVariants]

def splitWriteMergeDelete (p k : Value) : Expr :=
  .letIn .anon (sumUnitExpr 1 (productOffsetPath p.toExpr 1))
    (.letIn .anon (deleteExpr 3 p.toExpr) (.app k.toExpr []))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductClient
