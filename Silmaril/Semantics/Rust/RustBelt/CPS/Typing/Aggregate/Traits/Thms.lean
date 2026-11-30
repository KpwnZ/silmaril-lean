module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateTraits

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]

/-- Transfer exactly the two owned vectors to the receiving thread.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L143-148). -/
theorem product2_send (a b : PackedType GF) (left : Send a) (right : Send b) :
    Send (packedProduct2 a b) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_send a b left right

/-- Transfer the two shared views at their layout offsets.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L150-154). -/
theorem product2_sync (a b : PackedType GF) (left : Sync a) (right : Sync b) :
    Sync (packedProduct2 a b) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_sync a b left right

/-- Lift Send from every field.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L184-185). -/
theorem product_send (types : List (PackedType GF)) (components : ∀ ty ∈ types, Send ty) :
    Send (packedProduct types) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_send types components

/-- Lift Sync from every field.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L186-187). -/
theorem product_sync (types : List (PackedType GF)) (components : ∀ ty ∈ types, Sync ty) :
    Sync (packedProduct types) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_sync types components

/-- Transfer only the selected payload ownership.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L218-224). -/
theorem sum_send (types : List (PackedType GF)) (variants : ∀ ty ∈ types, Send ty) :
    Send (packedSum types) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_send types variants

/-- Transfer the selected shared payload with its original fractional header.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L226-232). -/
theorem sum_sync (types : List (PackedType GF)) (variants : ∀ ty ∈ types, Sync ty) :
    Sync (packedSum types) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_sync types variants

/-- The persistence field of binary product Copy.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L110-113). -/
theorem product2_ownership_copy (a b : PackedType GF)
    (left : OwnershipCopy a.own) (right : OwnershipCopy b.own) :
    OwnershipCopy (packedProduct2 a b).own :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_ownership_copy a b left right

/-- The persistence field of list product Copy.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L182-183). -/
theorem product_ownership_copy (types : List (PackedType GF))
    (components : ∀ ty ∈ types, OwnershipCopy ty.own) : OwnershipCopy (packedProduct types).own :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_ownership_copy types components

/-- The persistence field of sum Copy.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L177-184). -/
theorem sum_ownership_copy (types : List (PackedType GF))
    (variants : ∀ ty ∈ types, OwnershipCopy ty.own) : OwnershipCopy (packedSum types).own :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_ownership_copy types variants

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
