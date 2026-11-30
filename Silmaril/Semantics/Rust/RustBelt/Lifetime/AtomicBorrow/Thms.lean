module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Access
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Derived

public section

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

instance at_bor_persistent (γa γ : GName) (κ : Lft) (N : Namespace) (P : IProp GF) :
    Persistent (at_bor γa γ κ N P) := by
  unfold at_bor
  infer_instance

variable [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]

/-- Frozen `at_bor_acc` (`at_borrow.v:48–63`). Access removes the storage
and lifetime namespaces from the mask. Each close restores the full mask. -/
theorem at_bor_acc (γa γ : GName) (κ : Lft) (N : Namespace) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) (hN : ↑N ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ at_bor γa γ κ N P ={E,(E \ ↑N) \ ↑lftN}=∗
      (▷ P ∗ (▷ P ={(E \ ↑N) \ ↑lftN,E}=∗ True)) ∨
      (lft_dead γa κ ∗ |={(E \ ↑N) \ ↑lftN,E}=> True) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.at_bor_acc γa γ κ N P E hE hN

/-- Frozen `at_bor_acc_lftN` (`at_borrow.v:100–104`). -/
theorem at_bor_acc_lftN (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ at_bor γa γ κ lftN P ={E,E \ ↑lftN}=∗
      (▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ True)) ∨
      (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> True) := by
  simpa only [Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.diff_twice] using
    at_bor_acc γa γ κ lftN P E hE hE

/-- Frozen `bor_acc_atomic_cons` (`lifetime.v:29–42`). The delayed
empty-mask conversion rebuilds the original payload at backing death.
Closing returns the replacement at the caller's public lifetime. -/
theorem bor_acc_atomic_cons (γa γ : GName) (κ : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E,E \ ↑lftN}=∗
      (▷ P ∗ (∀ Q : IProp GF, ▷ (▷ Q ={∅}=∗ ▷ P) -∗
        ▷ Q ={E \ ↑lftN,E}=∗ bor γa γ κ Q)) ∨
      (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> True) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.bor_acc_atomic_cons γa γ κ P E hE

/-- Frozen `bor_acc_atomic` (`lifetime.v:44–53`). Close live access with
the same delayed payload or close dead access without a payload. -/
theorem bor_acc_atomic (γa γ : GName) (κ : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E,E \ ↑lftN}=∗
      (▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ bor γa γ κ P)) ∨
      (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> True) :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.bor_acc_atomic γa γ κ P E hE

/-- Frozen `bor_later` (`lifetime.v:102–111`). The logical step occurs
with the lifetime namespace removed. The close restores the caller mask. -/
theorem bor_later (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ iprop(▷ P) ={E}[E \ ↑lftN]▷=∗
      bor γa γ κ P :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.bor_later γa γ κ P E hE

/-- Frozen `bor_persistent` (`lifetime.v:122–130`). Return a delayed
persistent copy or a death witness, closing first in both branches. -/
theorem bor_persistent (γa γ : GName) (κ : Lft) (P : IProp GF) [Persistent P]
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E}=∗ ▷ P ∨ lft_dead γa κ :=
  Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.bor_persistent γa γ κ P E hE

end Silmaril.Semantics.Rust.RustBelt.Lifetime
