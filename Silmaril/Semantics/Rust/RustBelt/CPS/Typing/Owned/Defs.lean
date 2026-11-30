module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

/-!
Ownership interfaces for the allocation and deletion rules of frozen RustBelt
([Theorem 7.1](https://doi.org/10.1145/3158154)).

- [`type.v:22–48,676–684`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L22-48)
  (SHA-256 `044011bd867cb15e58b7cbf2a2e24876e198858d70010ede2f2e4b0b4f800110`).
- [`uninit.v:36–48`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L36-48)
  (SHA-256 `bcb3f4451a57eff9d71aee7c5e7bd357e5a1ba43a52aa27db7046e390ae56740`).
- [`new_delete.v:6–39`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/new_delete.v#L6-39)
  (SHA-256 `131156601e37fc852a8f9e95ed6a6368e549d5a5dada88c9f0c8354bf844ea42`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors}
local bi (IProp GF)

/-- The contents-length law `ty_size_eq` of the source semantic type. -/
def OwnershipHasSize (own : Ownership GF) (size : Nat) : Prop :=
  ∀ tid vs, own tid vs ⊢ ⌜vs.length = size⌝

/-- The ownership projection of `uninit n` constrains only the vector length. -/
def uninitOwnership (size : Nat) : Ownership GF :=
  fun _ vs => iprop(⌜vs.length = size⌝)

/-- The frozen `new` closure. Block 41 encodes Coq's positive block 42. -/
def newFn : Value :=
  .recursive .anon [.named "n"]
    (.case (.binOp .le (.var "n") (.lit (.int 0)))
      [.alloc (.var "n"), .lit (.loc ⟨41, 1337⟩)]) rfl

/-- The frozen `delete` closure. Its zero-size branch returns poison. -/
def deleteFn : Value :=
  .recursive .anon [.named "n", .named "loc"]
    (.case (.binOp .le (.var "n") (.lit (.int 0)))
      [.free (.var "n") (.var "loc"), .lit .poison]) rfl

def newExpr (n : Int) : Expr := .app newFn.toExpr [.lit (.int n)]

def deleteExpr (n : Int) (p : Expr) : Expr := .app deleteFn.toExpr [.lit (.int n), p]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
