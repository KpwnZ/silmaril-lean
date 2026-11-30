module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductOwned

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem product_offset_eval (p : Expr) (l : Location) (off : Nat)
    (eval : evalPath p = some (.lit (.loc l))) :
    evalPath (productOffsetPath p off) = some (.lit (.loc (l.shift off))) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.product_offset_eval p l off eval

theorem product_base_of_offset {p : Expr} {off : Nat} {l' : Location}
    (eval : evalPath (productOffsetPath p off) = some (.lit (.loc l'))) :
    ∃ l : Location, evalPath p = some (.lit (.loc l)) ∧ l.shift off = l' :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.product_base_of_offset eval

/-- Collect the source's sequential component extractions into one context extraction. -/
theorem tctx_extract_product_components (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) (types : List (PackedType GF)) (off : Nat)
    (T rest : TypeCtx GF) (extract : ExtractProductComponents E L p ptr types off T rest) :
    TypeCtxExtractCtx E L (hastyPtrOffsets p ptr types off) T rest :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_product_components E L p ptr types off T rest extract

/-- Frozen [`hasty_ptr_offsets_offset`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L19-31).
Reassociate two offsets in every hasty place without changing its interpretation. -/
theorem hasty_ptr_offsets_offset (tid : NaInvPoolName) (p : Expr) (l : Location)
    (off₁ off₂ : Nat) (ptr : PackedType GF → Ownership GF) (types : List (PackedType GF))
    (eval : evalPath p = some (.lit (.loc l))) :
    typeCtx tid (hastyPtrOffsets (productOffsetPath p off₁) ptr types off₂) ⊣⊢
      typeCtx tid (hastyPtrOffsets p ptr types (off₁ + off₂)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.hasty_ptr_offsets_offset tid p l off₁ off₂ ptr types eval

/-- The spatial equivalence behind frozen
[`tctx_split_own_prod2` and `tctx_merge_own_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L86-119). -/
theorem owned_prod2_at (n : Nat) (left right : PackedType GF) (tid : NaInvPoolName) (l : Location) :
    ownProductPointer n (packedProduct2 left right) tid [.lit (.loc l)] ⊣⊢
      ownProductPointer n left tid [.lit (.loc l)] ∗
        ownProductPointer n right tid [.lit (.loc (l.shift left.size))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.owned_prod2_at n left right tid l

/-- At an evaluated base, the whole product and its offset-indexed component
context are equivalent, at any starting offset and allocation denominator. -/
theorem owned_product_at_offset (tid : NaInvPoolName) (p : Expr) (l : Location)
    (eval : evalPath p = some (.lit (.loc l))) (n : Nat) (types : List (PackedType GF)) (off : Nat) :
    ownProductPointer n (packedProduct types) tid [.lit (.loc (l.shift off))] ⊣⊢
      typeCtx tid (hastyPtrOffsets p (ownProductPointer n) types off) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.owned_product_at_offset tid p l eval n types off

/-- Frozen [`tctx_split_own_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L86-102).
Split the two adjacent fields of an owned binary product. -/
theorem tctx_split_own_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (ownProductPointer n (packedProduct2 left right))]
      [.hasty p (ownProductPointer n left), .hasty (productOffsetPath p left.size) (ownProductPointer n right)] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_split_own_prod2 E L p n left right

/-- Frozen [`tctx_merge_own_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L104-119).
Recover the whole owning pointer from the two adjacent fields. -/
theorem tctx_merge_own_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (left right : PackedType GF) :
    TypeCtxIncl E L
      [.hasty p (ownProductPointer n left), .hasty (productOffsetPath p left.size) (ownProductPointer n right)]
      [.hasty p (ownProductPointer n (packedProduct2 left right))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_own_prod2 E L p n left right

/-- Frozen [`tctx_split_own_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L121-127).
Split the product at its prefix-sum offsets, including the empty product. -/
theorem tctx_split_own_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (ownProductPointer n (packedProduct types))]
      (hastyPtrOffsets p (ownProductPointer n) types 0) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_split_own_prod E L p n types

/-- Frozen [`tctx_merge_own_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L129-138).
Recover the whole owning pointer at its original path. The first field supplies the location. -/
theorem tctx_merge_own_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p (ownProductPointer n) types 0)
      [.hasty p (ownProductPointer n (packedProduct types))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_own_prod E L p n types nonempty

/-- The empty list has no field path to supply the location. A successful base path evaluation supplies it directly. -/
theorem tctx_merge_own_prod_nil (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (l : Location) (eval : evalPath p = some (.lit (.loc l))) :
    TypeCtxIncl (GF := GF) E L [] [.hasty p (ownProductPointer n (packedProduct []))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_own_prod_nil E L p n l eval

/-- Frozen [`tctx_extract_split_own_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L241-246).
Use a component extraction after splitting and keep the original context tail. -/
theorem tctx_extract_split_own_prod (E : ExternalCtx) (L : LocalCtx) (p p' : Expr) (n : Nat)
    (types : List (PackedType GF)) (own : Ownership GF) (T rest : TypeCtx GF)
    (take : TypeCtxExtractHasty E L p' own (hastyPtrOffsets p (ownProductPointer n) types 0) rest) :
    TypeCtxExtractHasty E L p' own (.hasty p (ownProductPointer n (packedProduct types)) :: T) (rest ++ T) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_split_own_prod E L p p' n types own T rest take

/-- Frozen [`tctx_extract_merge_own_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L285-289).
Extract the fields in layout order and reconstruct the product with the residual context. -/
theorem tctx_extract_merge_own_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p (ownProductPointer n) types 0 T rest) :
    TypeCtxExtractHasty E L p (ownProductPointer n (packedProduct types)) T rest :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_merge_own_prod E L p n types T rest nonempty extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
