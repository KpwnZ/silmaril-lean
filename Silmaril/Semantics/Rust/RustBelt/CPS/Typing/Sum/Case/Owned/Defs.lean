module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed Borrow

variable {GF : BundledGFunctors} [TypeG GF]

/-- The three linear entries delivered by the split branch of `type_case_own'`.
Each points into the original allocation with the original size parameter `n`. -/
noncomputable def ownedSumParts (p : Expr) (n : Nat) (types : List (PackedType GF))
    (ty : PackedType GF) (T : TypeCtx GF) : TypeCtx GF :=
  let pad := sumPayloadSize types - ty.size
  .hasty (.binOp .offset p (.lit (.int 0))) (ownPtrOwnership n 1 (uninitOwnership 1)) ::
  .hasty (sumPayloadPath p) (ownPtrOwnership n ty.size ty.own) ::
  .hasty (.binOp .offset p (.lit (.int (1 + (ty.size : Int)))))
    (ownPtrOwnership n pad (uninitOwnership pad)) :: T

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
