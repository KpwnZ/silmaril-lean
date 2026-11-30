module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

/-!
Fractured sharing and Copy layouts for frozen RustBelt POPL 2018 at
`eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`. The lifetime namespace
branch of the atomic borrow supplies the fractured-borrow storage.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- The lifetime-namespace branch of
[`at_borrow.v:10–15`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v#L10-15).
The registered slice and delayed payload equivalence are persistent.
The invariant owns the fraction of the stored slice index. -/
noncomputable def lftAtomicBorrow (κ : Lft) (P : IProp GF) : IProp GF :=
  iprop(∃ (backing : Lft) (i : SliceName),
    lft_incl G.atomicName κ backing ∗
    (∃ P' : IProp GF, ▷ □ (P' ↔ P) ∗ slice borN i P') ∗
    inv lftN (∃ q : Qp, indexed_borrow_own G.intersectionName backing i q .stored))

/-- The fractured-borrow payload. Its ghost fraction agrees with the
stored resource and the remainder is covered by a live lifetime token. -/
noncomputable def fracturedPayload (g : GName) (κ : Lft) (φ : Qp → IProp GF) : IProp GF :=
  iprop(∃ q : Qp, φ q ∗ iOwn (F := constOF Qp) g q ∗
    (⌜q = 1⌝ ∨ ∃ remainder : Qp, ⌜q + remainder = 1⌝ ∗ lft_tok G.atomicName remainder κ))

/-- The storage of frozen
[`frac_borrow.v:10–13`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L10-13).
The outer inclusion fixes the lifetime for the complementary token. -/
noncomputable def fracturedBorrow (κ : Lft) (φ : Qp → IProp GF) : IProp GF :=
  iprop(∃ (g : GName) (backing : Lft), lft_incl G.atomicName κ backing ∗
    lftAtomicBorrow backing (fracturedPayload g backing φ))

/-- A fixed cell layout with persistent value ownership. The size and
persistence fields are the ownership laws from frozen
[`type.v:22–29,392–402`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L392-402).
Sharing for this family uses one fractured borrow of the vector at that
layout. Access, sharing introduction, and reads are derived in the theorems. -/
structure FracturedCopyLayout (GF : BundledGFunctors) where
  size : Nat
  own : Ownership GF
  own_size : OwnershipHasSize own size
  own_copy : OwnershipCopy own

/-- The storage of frozen `ty_of_st.ty_shr`, extended to fixed-size vectors.
The same vector indexes both the fractured heap fraction and the delayed ownership. -/
noncomputable def fracturedShared (own : Ownership GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : IProp GF :=
  iprop(∃ vs, fracturedBorrow κ (fun q => mapstoVec l q vs) ∗ ▷ own tid vs)

/-- The fraction of the laid-out cells and ownership of the same vector. -/
def copyCellsAt (own : Ownership GF) (l : Location) (q : Qp) (tid : NaInvPoolName) : IProp GF :=
  iprop(∃ vs, mapstoVec l q vs ∗ own tid vs)

/-- The ownership projection of a shared reference into the fractured
sharing family, following frozen `shr_bor.v:10–17`. -/
noncomputable def shrCopyOwnership (κ : Lft) (own : Ownership GF) : Ownership GF
  | tid, [.lit (.loc l)] => fracturedShared own κ tid l
  | _, _ => iprop(False)

/-- The singleton integer ownership of frozen
[`int.v:9–16`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/int.v#L9-16). -/
def integerOwnership : Ownership GF := fun _ vs =>
  iprop(⌜∃ z : Int, vs = [.lit (.int z)]⌝)

/-- The integer instance of `ty_of_st.ty_shr` from
[`type.v:123–130`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L123-130).
Both conjuncts use the same vector. The delayed integer ownership is
outside the fractured borrow. -/
noncomputable def integerShared (κ : Lft) (tid : NaInvPoolName) (l : Location) : IProp GF :=
  iprop(∃ vs, fracturedBorrow κ (fun q => mapstoVec l q vs) ∗ ▷ integerOwnership tid vs)

/-- The ownership of `&shr{κ} int` from frozen
[`shr_bor.v:10–17`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L10-17).
The owned singleton location carries the pointee's actual sharing predicate. -/
noncomputable def shrIntOwnership (κ : Lft) : Ownership GF
  | tid, [.lit (.loc l)] => integerShared κ tid l
  | _, _ => iprop(False)

/-- The source's shared-location namespace and its per-location children. -/
def shrN : Namespace := lrustN .@ "shr"

def shrCellN (l : Location) : Namespace :=
  shrN .@ [Pos.Countable.encode l.block, Pos.Countable.encode l.offset]

/-- The source's `shr_locsE` over consecutive locations. -/
def shrLocsE (l : Location) : Nat → CoPset
  | 0 => ∅
  | n + 1 => ↑(shrCellN l) ∪ shrLocsE (l.shift 1) n

/-- A borrowed heap vector and its integer ownership describe the same values. -/
def integerCellsAt (l : Location) (q : Qp) (tid : NaInvPoolName) : IProp GF :=
  iprop(∃ vs, mapstoVec l q vs ∗ integerOwnership tid vs)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
