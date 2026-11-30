module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductBorrow

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`tctx_split_uniq_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L141-151). -/
theorem tctx_split_uniq_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (uniqueProductPointer κ (packedProduct2 left right))]
      [.hasty p (uniqueProductPointer κ left),
        .hasty (productOffsetPath p left.size) (uniqueProductPointer κ right)] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_split_uniq_prod2 E L p κ left right

/-- Frozen [`tctx_merge_uniq_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L153-163). -/
theorem tctx_merge_uniq_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L
      [.hasty p (uniqueProductPointer κ left),
        .hasty (productOffsetPath p left.size) (uniqueProductPointer κ right)]
      [.hasty p (uniqueProductPointer κ (packedProduct2 left right))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_uniq_prod2 E L p κ left right

/-- Frozen [`tctx_split_uniq_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L169-176). -/
theorem tctx_split_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (uniqueProductPointer κ (packedProduct types))]
      (hastyPtrOffsets p (uniqueProductPointer κ) types 0) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_split_uniq_prod E L p κ types

/-- Frozen [`tctx_merge_uniq_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L178-187). -/
theorem tctx_merge_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p (uniqueProductPointer κ) types 0)
      [.hasty p (uniqueProductPointer κ (packedProduct types))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_uniq_prod E L p κ types nonempty

/-- Frozen [`tctx_extract_split_uniq_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L248-253). -/
theorem tctx_extract_split_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p p' : Expr) (κ : Lft)
    (types : List (PackedType GF)) (own : Ownership GF) (T rest : TypeCtx GF)
    (take : TypeCtxExtractHasty E L p' own (hastyPtrOffsets p (uniqueProductPointer κ) types 0) rest) :
    TypeCtxExtractHasty E L p' own (.hasty p (uniqueProductPointer κ (packedProduct types)) :: T) (rest ++ T) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_split_uniq_prod E L p p' κ types own T rest take

/-- Frozen [`tctx_extract_merge_uniq_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L291-295). -/
theorem tctx_extract_merge_uniq_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p (uniqueProductPointer κ) types 0 T rest) :
    TypeCtxExtractHasty E L p (uniqueProductPointer κ (packedProduct types)) T rest :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_merge_uniq_prod E L p κ types T rest nonempty extract

/-- Frozen [`tctx_split_shr_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L190-199). -/
theorem tctx_split_shr_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L [.hasty p (sharedProductPointer κ (packedProduct2 left right))]
      [.hasty p (sharedProductPointer κ left),
        .hasty (productOffsetPath p left.size) (sharedProductPointer κ right)] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_split_shr_prod2 E L p κ left right

/-- Frozen [`tctx_merge_shr_prod2`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L201-210). -/
theorem tctx_merge_shr_prod2 (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (left right : PackedType GF) :
    TypeCtxIncl E L
      [.hasty p (sharedProductPointer κ left),
        .hasty (productOffsetPath p left.size) (sharedProductPointer κ right)]
      [.hasty p (sharedProductPointer κ (packedProduct2 left right))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_shr_prod2 E L p κ left right

/-- Frozen [`tctx_split_shr_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L216-223). -/
theorem tctx_split_shr_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) :
    TypeCtxIncl E L [.hasty p (sharedProductPointer κ (packedProduct types))]
      (hastyPtrOffsets p (sharedProductPointer κ) types 0) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_split_shr_prod E L p κ types

/-- Frozen [`tctx_merge_shr_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L225-234). -/
theorem tctx_merge_shr_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (nonempty : types ≠ []) :
    TypeCtxIncl E L (hastyPtrOffsets p (sharedProductPointer κ) types 0)
      [.hasty p (sharedProductPointer κ (packedProduct types))] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_merge_shr_prod E L p κ types nonempty

/-- Frozen [`tctx_extract_split_shr_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L255-262). -/
theorem tctx_extract_split_shr_prod (E : ExternalCtx) (L : LocalCtx) (p p' : Expr) (κ : Lft)
    (types : List (PackedType GF)) (own : Ownership GF) (T rest : TypeCtx GF)
    (take : TypeCtxExtractHasty E L p' own (hastyPtrOffsets p (sharedProductPointer κ) types 0) rest) :
    TypeCtxExtractHasty E L p' own (.hasty p (sharedProductPointer κ (packedProduct types)) :: T)
      (.hasty p (sharedProductPointer κ (packedProduct types)) :: T) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_split_shr_prod E L p p' κ types own T rest take

/-- Frozen [`tctx_extract_merge_shr_prod`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L297-301). -/
theorem tctx_extract_merge_shr_prod (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (types : List (PackedType GF)) (T rest : TypeCtx GF) (nonempty : types ≠ [])
    (extract : ExtractProductComponents E L p (sharedProductPointer κ) types 0 T rest) :
    TypeCtxExtractHasty E L p (sharedProductPointer κ (packedProduct types)) T rest :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.tctx_extract_merge_shr_prod E L p κ types T rest nonempty extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
