module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtype

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The binary transport consumes each field once and keeps the shared field offsets.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L89-105). -/
theorem product2_type_incl (a b c d : PackedType GF) :
    ⊢ type_incl a b -∗ type_incl c d -∗ type_incl (packedProduct2 a c) (packedProduct2 b d) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_type_incl a b c d

/-- Frozen contextual binary product monotonicity.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L89-105). -/
theorem product2_mono (E : ExternalCtx) (L : LocalCtx) (a b c d : PackedType GF)
    (head : subtype E L a b) (tail : subtype E L c d) :
    subtype E L (packedProduct2 a c) (packedProduct2 b d) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_mono E L a b c d head tail

/-- Lift componentwise subtyping through the packed product fold.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L170-175). -/
theorem product_mono' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (sub : List.Forall₂ (subtype E L) source target) :
    subtype E L (packedProduct source) (packedProduct target) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_mono' E L source target sub

/-- Lift binary product equivalence in both directions.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L106-108). -/
theorem product2_proper (E : ExternalCtx) (L : LocalCtx) (a b c d : PackedType GF)
    (head : eqtype E L a b) (tail : eqtype E L c d) :
    eqtype E L (packedProduct2 a c) (packedProduct2 b d) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_proper E L a b c d head tail

/-- Lift componentwise equivalence through the packed product fold.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L176-181). -/
theorem product_proper' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (eq : List.Forall₂ (eqtype E L) source target) :
    eqtype E L (packedProduct source) (packedProduct target) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_proper' E L source target eq

/-- Keep the selected tag, vector, and padding while transporting the matching payload.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L126-162). -/
theorem sum_mono' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (sub : List.Forall₂ (subtype E L) source target) :
    subtype E L (packedSum source) (packedSum target) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_mono' E L source target sub

/-- Lift variantwise equivalence in both directions.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L163-171). -/
theorem sum_proper' (E : ExternalCtx) (L : LocalCtx) (source target : List (PackedType GF))
    (eq : List.Forall₂ (eqtype E L) source target) :
    eqtype E L (packedSum source) (packedSum target) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_proper' E L source target eq

/-- Reassociate the same components and their locations.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L200-214). -/
theorem prod2_assoc (E : ExternalCtx) (L : LocalCtx) (a b c : PackedType GF) :
    eqtype E L (packedProduct2 (packedProduct2 a b) c) (packedProduct2 a (packedProduct2 b c)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod2_assoc E L a b c

/-- Remove or insert the leading zero-width unit.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L216-226). -/
theorem prod2_unit_leftid (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) :
    eqtype E L (packedProduct2 packedUnit ty) ty :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod2_unit_leftid E L ty

/-- Remove or insert the trailing zero-width unit.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L228-236). -/
theorem prod2_unit_rightid (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) :
    eqtype E L (packedProduct2 ty packedUnit) ty :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod2_unit_rightid E L ty

/-- Flatten a packed subproduct within its prefix and suffix.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L238-243). -/
theorem prod_flatten (E : ExternalCtx) (L : LocalCtx)
    (prefixTypes inner suffixTypes : List (PackedType GF)) :
    eqtype E L (packedProduct (prefixTypes ++ packedProduct inner :: suffixTypes))
      (packedProduct (prefixTypes ++ inner ++ suffixTypes)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod_flatten E L prefixTypes inner suffixTypes

/-- Flatten a packed leading subproduct.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L245-247). -/
theorem prod_flatten_l (E : ExternalCtx) (L : LocalCtx)
    (inner suffixTypes : List (PackedType GF)) :
    eqtype E L (packedProduct (packedProduct inner :: suffixTypes)) (packedProduct (inner ++ suffixTypes)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod_flatten_l E L inner suffixTypes

/-- Flatten a packed trailing subproduct.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L248-250). -/
theorem prod_flatten_r (E : ExternalCtx) (L : LocalCtx)
    (prefixTypes inner : List (PackedType GF)) :
    eqtype E L (packedProduct (prefixTypes ++ [packedProduct inner])) (packedProduct (prefixTypes ++ inner)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod_flatten_r E L prefixTypes inner

/-- Flatten two adjacent packed products.
[Frozen source](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L251-253). -/
theorem prod_app (E : ExternalCtx) (L : LocalCtx) (left right : List (PackedType GF)) :
    eqtype E L (packedProduct [packedProduct left, packedProduct right]) (packedProduct (left ++ right)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.prod_app E L left right

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
