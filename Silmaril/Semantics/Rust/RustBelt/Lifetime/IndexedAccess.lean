module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.IndexedAccess

public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI

variable {GF : BundledGFunctors}
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]

local bi (IProp GF)

/-- Fractions share the description of the same stored borrow index. -/
theorem indexed_stored_fractional (γ : GName) (κ : Lft) (i : SliceName) (r s : Qp) :
    indexed_borrow_own (GF := GF) γ κ i (r + s) .stored ⊣⊢
      indexed_borrow_own γ κ i r .stored ∗ indexed_borrow_own γ κ i s .stored :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.indexed_stored_fractional γ κ i r s

instance indexed_stored_timeless (γ : GName) (κ : Lft) (i : SliceName) (r : Qp) :
    Timeless (indexed_borrow_own (GF := GF) γ κ i r .stored) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.indexed_stored_timeless γ κ i r

variable [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

/-- Frozen `idx_bor_atomic_acc` (`model/accessors.v:111–145`). The live close
refills the same slice. The dead close returns its exact stored index fraction
without a payload. Both restore the original mask. -/
theorem idx_bor_atomic_acc (γa γ : GName) (κ backing : Lft) (i : SliceName) (P : IProp GF)
    (r : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ idx_bor γa κ backing i P -∗
      indexed_borrow_own γ backing i r .stored ={E,E \ ↑lftN}=∗
        (▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ indexed_borrow_own γ backing i r .stored)) ∨
        (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> indexed_borrow_own γ backing i r .stored) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.idx_bor_atomic_acc γa γ κ backing i P r E hE

/-- The live-token case of frozen
[`idx_bor_atomic_acc`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/accessors.v#L111-139)
at the registered lifetime. Management stays open across the masked update.
Closing fills the same slice and restores its stored index fraction, the
lifetime token, and the caller's mask. -/
theorem raw_idx_bor_atomic_acc_tok (γa γ : GName) (κ : Lft) (i : SliceName) (P : IProp GF)
    (r q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ slice borN i P -∗
      indexed_borrow_own γ κ i r .stored -∗ lft_tok γa q κ ={E,E \ ↑lftN}=∗
        ▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗
          indexed_borrow_own γ κ i r .stored ∗ lft_tok γa q κ) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.raw_idx_bor_atomic_acc_tok γa γ κ i P r q E hE

end Silmaril.Semantics.Rust.RustBelt.Lifetime
