module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Traits.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopy

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [unit0_copy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L23-30).
The zero-width loan reserves the empty footprint and returns the original token. -/
theorem unit_copy : PackedCopy (packedUnit (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.unit_copy

/-- Frozen [product2_copy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L110-141).
Lend one fraction across both component vectors. Return both original
component loans and rejoin the pool and lifetime fractions. -/
theorem product2_copy (a b : PackedType GF) (copyA : PackedCopy a) (copyB : PackedCopy b) :
    PackedCopy (packedProduct2 a b) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_copy a b copyA copyB

/-- Frozen [product_copy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L182-183)
for arbitrary packed field lists, including empty and zero-width fields. -/
theorem product_copy (types : List (PackedType GF)) (copies : ∀ ty ∈ types, PackedCopy ty) :
    PackedCopy (packedProduct types) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_copy types copies

/-- Frozen [sum_copy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L177-216).
The retained header fraction pins the original tag. Its padding and
the selected payload rejoin at their original addresses and fractions. -/
theorem sum_copy (types : List (PackedType GF)) (copies : ∀ ty ∈ types, PackedCopy ty) :
    PackedCopy (packedSum types) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_copy types copies

/-- Frozen [read_shr](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L85-97)
for the full packed Copy contract and ordinary shared-reference ownership.
The read close restores the original reference, pool and local fraction. -/
theorem read_shr (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (ty : PackedType GF)
    (copy : PackedCopy ty) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (sharedRef κ ty).own ty.own (sharedRef κ ty).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.read_shr E L κ ty copy alive

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
