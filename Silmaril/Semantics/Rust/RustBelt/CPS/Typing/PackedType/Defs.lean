module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Iris.OFE Lifetime Shared
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen product `T` (`type.v:169–171`). Size is discrete and the
ownership and sharing functions use pointwise step-indexed distance. -/
abbrev TypeData (GF : BundledGFunctors) :=
  (DiscreteO Nat × Ownership GF) × (Lft → NaInvPoolName → Location → IProp GF)

/-- The complete predicate `P` on frozen type data (`type.v:172–178`). -/
def TypeLaws (data : TypeData GF) : Prop :=
  (∀ κ tid l, Persistent (data.2 κ tid l)) ∧
  OwnershipHasSize data.1.2 data.1.1.car ∧
  (∀ (E : CoPset) κ l tid q, ↑lftN ⊆ E →
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l data.1.2 tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ data.2 κ tid l ∗ lft_tok G.atomicName q κ) ∧
  (∀ κ κ' tid l, ⊢ lft_incl G.atomicName κ' κ -∗ data.2 κ tid l -∗ data.2 κ' tid l)

/-- Frozen `type_pack` represented as the subtype of lawful type data. -/
abbrev PackedType (GF : BundledGFunctors) [TypeG GF] := { data : TypeData GF // TypeLaws data }

def type_pack (data : TypeData GF) (laws : TypeLaws data) : PackedType GF := ⟨data, laws⟩

def type_unpack (ty : PackedType GF) : TypeData GF := ty.val

def PackedType.size (ty : PackedType GF) : Nat := (type_unpack ty).1.1.car

def PackedType.own (ty : PackedType GF) : Ownership GF := (type_unpack ty).1.2

def PackedType.shared (ty : PackedType GF) : Lft → NaInvPoolName → Location → IProp GF :=
  (type_unpack ty).2

/-- Recover the original representation including persistence, sharing and
lifetime shortening. -/
def PackedType.toPointee (ty : PackedType GF) : PointeeSharing GF where
  own := ty.own
  shared := ty.shared
  shared_persistent := ty.property.1
  share κ tid l q E hE := ty.property.2.2.1 E κ l tid q hE
  shorten := ty.property.2.2.2

/-- The sole extra input to the bridge is the actual ownership-size law. -/
def packPointee (ty : PointeeSharing GF) (size : Nat) (sized : OwnershipHasSize ty.own size) :
    PackedType GF :=
  type_pack ((⟨size⟩, ty.own), ty.shared)
    ⟨ty.shared_persistent, sized, fun E κ l tid q hE => ty.share κ tid l q E hE, ty.shorten⟩

/-- Frozen `type_incl` (`type.v:523–526`) with sizes read from the packs. -/
noncomputable def type_incl (source target : PackedType GF) : IProp GF :=
  pointeeTypeIncl source.toPointee target.toPointee source.size target.size

/-- Contextual subtype at any local fraction (`type.v:530–532`). -/
def subtype (E : ExternalCtx) (L : LocalCtx) (source target : PackedType GF) : Prop :=
  ∀ q : Qp, ⊢ localCtxAt q L -∗ □ (externalCtx E -∗ type_incl source target)

/-- The source's size-one shared-reference interpretation in the pack. -/
noncomputable def sharedRef (κ : Lft) (ty : PackedType GF) : PackedType GF :=
  packPointee (sharedReference κ ty.toPointee) 1 (by
    intro tid vs
    change shrOwnership (ty.shared κ) tid vs ⊢ ⌜vs.length = 1⌝
    unfold shrOwnership
    split
    · exact pure_intro rfl
    · exact false_elim)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
