module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Borrow.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductBorrowClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Extract the integer behind the zero-width field, write through it, and merge
the unique fields. The actual lifetime end recovers the full original owner. -/
theorem registered_product_write_end (κ : Lft) (L : LocalCtx) (p : Expr) (n : Int) (k : Value)
    (frame : TypeCtxEntry GF) :
    let product := packedProduct (fields (GF := GF))
    let owner := ownProductPointer 3 product
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p (uniqueProductPointer κ product), .blocked p κ owner] (splitWriteMergeEnd p n k)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient.registered_product_write_end κ L p n k frame

/-- Establish the registered borrow and the blocked owner from the same allocation. -/
theorem borrow_product_write_end (κ : Lft) (L : LocalCtx) (p : Expr) (n : Int) (k : Value)
    (frame : TypeCtxEntry GF) :
    let product := packedProduct (fields (GF := GF))
    let owner := ownProductPointer 3 product
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p owner] (splitWriteMergeEnd p n k)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient.borrow_product_write_end κ L p n k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductLoanClient
