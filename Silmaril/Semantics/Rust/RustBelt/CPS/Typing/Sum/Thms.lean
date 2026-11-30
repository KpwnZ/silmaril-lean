module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Sum

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

instance sumHeader_fractional (l : Location) (i size maxSize : Nat) :
    Fractional (sumHeader (GF := GF) l i size maxSize) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sumHeader_fractional l i size maxSize

/-- A selected variant fits in the sum's reserved payload width. -/
theorem sum_payload_fits (types : List (PackedType GF)) (tag : Nat) (ty : PackedType GF)
    (lookup : types[tag]? = some ty) : ty.size ≤ sumPayloadSize types :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_payload_fits types tag ty lookup

theorem sum_ownership_has_size (types : List (PackedType GF)) :
    OwnershipHasSize (sumOwnership types) (1 + sumPayloadSize types) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_ownership_has_size types

/-- Split a fractional vector into its selected payload, tag, and exact padding.
The reverse direction reconstructs the same sum vector at the same fraction. -/
theorem split_sum_copy_cells (types : List (PackedType GF)) (tid : NaInvPoolName) (l : Location)
    (q : Qp) :
    copyCellsAt (sumOwnership types) l q tid ⊣⊢
      ∃ i : Nat, match types[i]? with
        | none => False
        | some ty => sumHeader l i ty.size (sumPayloadSize types) q ∗
            copyCellsAt ty.own (l.shift 1) q tid :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.split_sum_copy_cells types tid l q

theorem split_sum_mt (types : List (PackedType GF)) (tid : NaInvPoolName) (l : Location) :
    ownedCells l (sumOwnership types) tid ⊣⊢ ∃ i : Nat, sumSplitPayload types tid l i :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.split_sum_mt types tid l

instance sum_shared_persistent (types : List (PackedType GF)) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : Persistent (sumShared types κ tid l) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_shared_persistent types κ tid l

theorem sum_share (types : List (PackedType GF)) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor (TypeG.atomicName GF) (TypeG.intersectionName GF) κ
      (ownedCells l (sumOwnership types) tid) -∗
      lft_tok (TypeG.atomicName GF) q κ ={E}=∗ sumShared types κ tid l ∗ lft_tok (TypeG.atomicName GF) q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_share types κ tid l q E hE

theorem sum_shared_shorten (types : List (PackedType GF)) (κ κ' : Lft) (tid : NaInvPoolName)
    (l : Location) :
    ⊢ lft_incl (TypeG.atomicName GF) κ' κ -∗ sumShared types κ tid l -∗ sumShared types κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_shared_shorten types κ κ' tid l

/-- Frozen [`sum`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/sum.v#L55-85)
over packed payloads with checked sharing and lifetime shortening. -/
noncomputable def packedSum (types : List (PackedType GF)) : PackedType GF :=
  packPointee
    { own := sumOwnership types
      shared := sumShared types
      shared_persistent := fun _ _ _ => inferInstance
      share := sum_share types
      shorten := sum_shared_shorten types }
    (1 + sumPayloadSize types) (sum_ownership_has_size types)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
