module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Iris Iris.BI Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`bor_iff`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/primitive.v#L385-413)
changes the public payload through a guarded equivalence at the same registered index. -/
theorem bor_iff (κ : Lft) (P Q : IProp GF) :
    ⊢ (▷ □ (P ↔ Q)) -∗ bor G.atomicName G.intersectionName κ P -∗
      bor G.atomicName G.intersectionName κ Q :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.bor_iff κ P Q

/-- Transport the delayed sharing portion of a shared view. The included
lifetime loans a token to the old view and recovers the exact original token
after the masked step. -/
theorem delayed_sharing_mono (source target : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName)
    (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗
      (□ ∀ (k : Lft) (t : NaInvPoolName) (a : Location), source.shared k t a -∗ target.shared k t a) -∗
      delayedSharing source.toPointee κ tid l -∗ delayedSharing target.toPointee κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.delayed_sharing_mono source target κ κ' tid l

/-- The shared-lifetime shortening law from frozen
[`uniq_bor.v:33–43`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L33-43). -/
theorem uniq_shared_shorten (ty : PackedType GF) (κ outer outer' : Lft) (tid : NaInvPoolName)
    (l : Location) :
    ⊢ lft_incl G.atomicName outer' outer -∗
      uniqShared κ outer ty.toPointee tid l -∗ uniqShared κ outer' ty.toPointee tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.uniq_shared_shorten ty κ outer outer' tid l

/-- The size-one packed interpretation of frozen
[`uniq_bor`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L11-43). -/
noncomputable def packedUniqueRef (κ : Lft) (ty : PackedType GF) : PackedType GF :=
  packPointee
    { own := uniqOwnership κ ty.own
      shared := fun outer => uniqShared κ outer ty.toPointee
      shared_persistent := by
        intro outer tid l
        unfold uniqShared delayedSharing
        infer_instance
      share := fun outer tid l q E hE => share_uniq ty.toPointee κ outer tid l q E hE
      shorten := fun outer outer' tid l => uniq_shared_shorten ty κ outer outer' tid l }
    1 (by
      intro tid vs
      change uniqOwnership κ ty.own tid vs ⊢ ⌜vs.length = 1⌝
      unfold uniqOwnership
      split
      · exact pure_intro rfl
      · exact false_elim)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
