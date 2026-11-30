module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Access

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

end Silmaril.Semantics.Rust.RustBelt.Lifetime
