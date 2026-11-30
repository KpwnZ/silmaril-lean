module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Product

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Iris.Std Lifetime Shared
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`split_prod_mt`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L38-52).
Split or rejoin the same points-to fraction at the actual component boundary. -/
theorem split_prod_mt (left right : PackedType GF) (tid : NaInvPoolName) (q : Qp) (l : Location) :
    copyCellsAt (product2Ownership left right) l q tid ⊣⊢
      copyCellsAt left.own l q tid ∗ copyCellsAt right.own (l.shift left.size) q tid :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.split_prod_mt left right tid q l

theorem product2_size (left right : PackedType GF) :
    OwnershipHasSize (product2Ownership left right) (left.size + right.size) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_size left right

theorem product2_persistent (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (product2Shared left right κ tid l) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_persistent left right κ tid l

/-- The registered-borrow split premise of frozen `tctx_split_uniq_prod2`. -/
theorem bor_product2_split (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (product2Ownership left right) tid) ={E}=∗
      bor G.atomicName G.intersectionName κ (ownedCells l left.own tid) ∗
      bor G.atomicName G.intersectionName κ (ownedCells (l.shift left.size) right.own tid) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.bor_product2_split left right κ tid l E hE

/-- The registered-borrow recombination premise of frozen `tctx_merge_uniq_prod2`. -/
theorem bor_product2_merge (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l left.own tid) -∗
      bor G.atomicName G.intersectionName κ (ownedCells (l.shift left.size) right.own tid) ={E}=∗
      bor G.atomicName G.intersectionName κ (ownedCells l (product2Ownership left right) tid) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.bor_product2_merge left right κ tid l E hE

theorem product2_share (left right : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (product2Ownership left right) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ product2Shared left right κ tid l ∗ lft_tok G.atomicName q κ :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_share left right κ tid l q E hE

theorem product2_shorten (left right : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName)
    (l : Location) : ⊢ lft_incl G.atomicName κ' κ -∗
      product2Shared left right κ tid l -∗ product2Shared left right κ' tid l :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product2_shorten left right κ κ' tid l

/-- Frozen [`product2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L54-76)
with the actual adjacent ownership and sharing interpretations. -/
noncomputable def packedProduct2 (left right : PackedType GF) : PackedType GF :=
  packPointee
    { own := product2Ownership left right
      shared := product2Shared left right
      shared_persistent := product2_persistent left right
      share := product2_share left right
      shorten := product2_shorten left right }
    (left.size + right.size) (product2_size left right)

/-- Frozen [`product`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L156-157),
the right fold of the binary product with unit. -/
noncomputable def packedProduct (types : List (PackedType GF)) : PackedType GF :=
  types.foldr packedProduct2 packedUnit

theorem packed_product_size (types : List (PackedType GF)) :
    (packedProduct types).size = (types.map PackedType.size).sum := by
  induction types with
  | nil => rfl
  | cons head types ih => exact congrArg (head.size + ·) ih

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
