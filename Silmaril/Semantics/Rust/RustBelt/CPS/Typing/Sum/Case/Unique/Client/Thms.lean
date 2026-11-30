module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Unique.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCaseUniqueClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Case on a registered sum borrow. Arm zero writes through the unique payload
at offset one, and arm one keeps the original borrow. Ending the lifetime
returns the original packed owning pointer with the unchanged frame. -/
theorem case_unique_write_end (κ : Lft) (L : LocalCtx) (p : Expr)
    (n : Int) (k : Value) (frame : TypeCtxEntry GF) :
    let sum := packedSum (uniqueCaseVariants (GF := GF))
    let owner := ownPtrOwnership 3 sum.size sum.own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p (uniqOwnership κ sum.own), .blocked p κ owner]
      (uniqueSumCaseClient p n k)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.case_unique_write_end κ L p n k frame

/-- Establish the registered borrow and its blocked owner from the same initialized
owning pointer before running the case. -/
theorem borrow_case_unique_write_end (κ : Lft) (L : LocalCtx) (p : Expr)
    (n : Int) (k : Value) (frame : TypeCtxEntry GF) :
    let sum := packedSum (uniqueCaseVariants (GF := GF))
    let owner := ownPtrOwnership 3 sum.size sum.own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame, .hasty p owner]⟩
    (⊢ typedBody [] ((κ, []) :: L) [ret]
      [frame, .hasty p owner]
      (uniqueSumCaseClient p n k)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.borrow_case_unique_write_end κ L p n k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
