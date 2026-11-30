module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- A two-cell product with the changed reference at offset one. -/
noncomputable def shortVariant (ty : PackedType GF) (κ : Lft) : PackedType GF :=
  packedProduct [packedSum [packedUnit], packedUnit, sharedRef κ ty]

/-- The longer variant reserves an extra padding cell for the shorter variant. -/
noncomputable def variants (ty : PackedType GF) (κ : Lft) : List (PackedType GF) :=
  [shortVariant ty κ, packedProduct [packedSum [packedSum [packedUnit]], packedSum [packedUnit]]]

def aggregateCase (p : Expr) (split whole : Value) : Expr :=
  .case (.read .na1 p) [.app split.toExpr [], .app whole.toExpr []]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient
