module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Unique product entries own the ordinary registered borrow of the selected type. -/
noncomputable def uniqueProductPointer (κ : Lft) (ty : PackedType GF) : Ownership GF :=
  uniqOwnership κ ty.own

/-- Shared product entries use the packed shared-reference interpretation. -/
noncomputable def sharedProductPointer (κ : Lft) (ty : PackedType GF) : Ownership GF :=
  (sharedRef κ ty).own

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
