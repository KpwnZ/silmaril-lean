module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fractured

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `bor_fracture` (`frac_borrow.v:39–54`). The full payload and a
new fractional ghost enter live storage. A dead lifetime supplies an empty
slice at the lifetime namespace. -/
theorem bor_fracture (κ : Lft) (φ : Qp → IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (φ 1) ={E}=∗ fracturedBorrow κ φ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.bor_fracture κ φ E hE

/-- Frozen `frac_bor_atomic_acc` (`frac_borrow.v:56–67`). Return the same
delayed fraction to close, or close the dead branch without a payload. -/
theorem frac_bor_atomic_acc (κ : Lft) (φ : Qp → IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ fracturedBorrow κ φ ={E,E \ ↑lftN}=∗
      (∃ r : Qp, ▷ φ r ∗ (▷ φ r ={E \ ↑lftN,E}=∗ True)) ∨
      (lft_dead G.atomicName κ ∗ |={E \ ↑lftN,E}=> True) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.frac_bor_atomic_acc κ φ E hE

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
