module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow

/-!
Frozen [`na_borrow.v:33–57`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/na_borrow.v#L33-57)
(SHA-256 `6377ba76f07fc00be8cc5cd60cc2f23393cf61f6abb3b8e153f1d74cd12c9a0b`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Allocate the thread-local invariant with the actual exclusive stored index. -/
theorem bor_na (κ : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ bor G.atomicName G.intersectionName κ P ={E}=∗ naBorrow κ tid N P :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.bor_na κ tid N P E hE

/-- Shorten the descriptor lifetime while keeping the same stored index. -/
theorem na_bor_shorten (κ κ' : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF) :
    ⊢ lft_incl G.atomicName κ κ' -∗ naBorrow κ' tid N P -∗ naBorrow κ tid N P :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.na_bor_shorten κ κ' tid N P

/-- Lend the delayed payload at the caller mask and return its exact index, lifetime token, and pool on close. -/
theorem na_bor_acc (κ : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ⊆ E) (hNE : ↑N ⊆ E) (hNF : ↑N ⊆ F) :
    ⊢ lftCtx -∗ naBorrow κ tid N P -∗ lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F ={E}=∗
      (▷ P) ∗ NonAtomicInvariant.own tid (F \ ↑N) ∗
      (▷ P -∗ NonAtomicInvariant.own tid (F \ ↑N) ={E}=∗
        lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.na_bor_acc κ tid N P q E F hE hNE hNF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
