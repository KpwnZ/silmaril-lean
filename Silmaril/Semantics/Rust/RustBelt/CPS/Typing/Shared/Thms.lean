module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fractured
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Integer

/-!
The integer ownership and sharing laws follow
[`int.v:9–16`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/int.v#L9-16)
(SHA-256 `86977d35df74dd39495935e928ac1970f857a16e8ad795ddfbfa7748daf13571`)
and [`type.v:22–48,123–147`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L123-147)
(SHA-256 `044011bd867cb15e58b7cbf2a2e24876e198858d70010ede2f2e4b0b4f800110`).
The borrow storage follows
[`at_borrow.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v)
(SHA-256 `87760a92f5accfb55e20b0db74b34c42023aee723910aa2f400b63c973c02f5f`)
and [`frac_borrow.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v)
(SHA-256 `3a666623bdf8076e30c2b4666cdad5e3496d5c04022317f7c71be356f3130f07`).

The live token already required by `ty_share` lets the proof use ordinary
replacement access for witness selection and for fracture introduction.
The token-free `bor_fracture` also needs the atomic dead branch. The
`Copy.copy_shr_acc` law still needs `at_bor_acc_tok` at `lftN), followed
by `frac_bor_acc`. Atomic access must preserve the indexed slice and
restore the lifetime mask. Fractured access must lend, park and rejoin the
matching heap, ghost and lifetime fractions. Iris Lean supplies
`NonAtomicInvariant.own_acc` for the separate thread-pool capability.
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors}
local bi (IProp GF)

instance integerOwnership_persistent (tid : NaInvPoolName) (vs : List Value) :
    Persistent (integerOwnership (GF := GF) tid vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integerOwnership_persistent tid vs

theorem integer_ownership_has_size : OwnershipHasSize (integerOwnership (GF := GF)) 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_ownership_has_size

variable [G : TypeG GF]

instance lftAtomicBorrow_persistent (κ : Lft) (P : IProp GF) :
    Persistent (lftAtomicBorrow κ P) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.lftAtomicBorrow_persistent κ P

instance fracturedBorrow_persistent (κ : Lft) (φ : Qp → IProp GF) :
    Persistent (fracturedBorrow κ φ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fracturedBorrow_persistent κ φ

instance integerShared_persistent (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (integerShared (GF := GF) κ tid l) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integerShared_persistent κ tid l

/-- Source [`bor_share_lftN`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v#L40-46).
Deposit the stored index in a lifetime-namespace invariant and retain the
persistent slice description. Lean's invariant allocation allows any mask. -/
theorem bor_share_lftN (κ : Lft) (P : IProp GF) (E : CoPset) :
    ⊢ bor G.atomicName G.intersectionName κ P ={E}=∗ lftAtomicBorrow κ P :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.bor_share_lftN κ P E

/-- The token-backed live case of source
[`bor_fracture`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L39-54).
Store the full payload and fractional ghost name, and guard the original
borrow's death recovery by the complementary token condition. -/
theorem bor_fracture_tok (κ : Lft) (φ : Qp → IProp GF) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (φ 1) -∗ lft_tok G.atomicName q κ ={E}=∗
      fracturedBorrow κ φ ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.bor_fracture_tok κ φ q E hE

/-- Source `frac_bor_shorten`. The outer inclusion changes while the
registered backing slice and its complementary token lifetime stay fixed. -/
theorem frac_bor_shorten (κ κ' : Lft) (φ : Qp → IProp GF) :
    ⊢ lft_incl G.atomicName κ κ' -∗ fracturedBorrow κ' φ -∗ fracturedBorrow κ φ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.frac_bor_shorten κ κ' φ

/-- Frozen `ty_shr_mono` for integer sharing. -/
theorem integer_shr_mono (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ integerShared κ tid l -∗ integerShared κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_shr_mono κ κ' tid l

/-- Frozen `ty_share` for primitive integers, with the source caller mask
and lifetime token unchanged by the share update. -/
theorem integer_share (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ integerShared κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_share κ tid l q E hE

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
