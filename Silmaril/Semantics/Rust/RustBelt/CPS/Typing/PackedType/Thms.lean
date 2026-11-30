module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Inclusion
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.OFE

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Iris.OFE Lifetime Shared
open Operational (Location)
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

@[simp] theorem unpack_pack (data : TypeData GF) (laws : TypeLaws data) :
    type_unpack (type_pack data laws) = data := rfl

@[simp] theorem pack_unpack (ty : PackedType GF) : type_pack (type_unpack ty) ty.property = ty := rfl

@[simp] theorem toPointee_packPointee (ty : PointeeSharing GF) (size : Nat)
    (sized : OwnershipHasSize ty.own size) : (packPointee ty size sized).toPointee = ty := rfl

@[simp] theorem unpack_packPointee (ty : PointeeSharing GF) (size : Nat)
    (sized : OwnershipHasSize ty.own size) :
    type_unpack (packPointee ty size sized) = ((⟨size⟩, ty.own), ty.shared) := rfl

theorem unpack_dist {a b : PackedType GF} {n : Nat} :
    a ≡{n}≡ b ↔ type_unpack a ≡{n}≡ type_unpack b := Iff.rfl

theorem owned_size (ty : PackedType GF) : OwnershipHasSize ty.own ty.size := ty.property.2.1

instance shared_persistent (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (ty.shared κ tid l) := ty.toPointee.shared_persistent κ tid l

theorem share (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location)
    (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l ty.own tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ ty.shared κ tid l ∗ lft_tok G.atomicName q κ :=
  ty.toPointee.share κ tid l q E hE

theorem shared_shorten (ty : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ ty.shared κ tid l -∗ ty.shared κ' tid l :=
  ty.toPointee.shorten κ κ' tid l

/-- The four packed laws hold at the completion (`type.v:210–221`). -/
theorem type_laws_limit_preserving : LimitPreserving (TypeLaws (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_laws_limit_preserving

instance packedType_cofe : IsCOFE (PackedType GF) :=
  sigCofe type_laws_limit_preserving

theorem size_dist {a b : PackedType GF} {n : Nat} (h : a ≡{n}≡ b) : a.size = b.size :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.size_dist h

instance own_ne (tid : NaInvPoolName) (vs : List Value) :
    NonExpansive (fun ty : PackedType GF => ty.own tid vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.own_ne tid vs

instance shared_ne (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    NonExpansive (fun ty : PackedType GF => ty.shared κ tid l) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shared_ne κ tid l

instance type_incl_ne : NonExpansive₂ (type_incl (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_incl_ne

instance type_incl_persistent (source target : PackedType GF) : Persistent (type_incl source target) := by
  unfold type_incl pointeeTypeIncl
  infer_instance

/-- Frozen `type_incl_refl` and `type_incl_trans` (`type.v:550–561`). -/
theorem type_incl_refl (ty : PackedType GF) : ⊢ type_incl ty ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_incl_refl ty

theorem type_incl_trans (a b c : PackedType GF) :
    ⊢ type_incl a b -∗ type_incl b c -∗ type_incl a c :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_incl_trans a b c

theorem subtype_refl (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) :
    subtype E L ty ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.subtype_refl E L ty

/-- The transitive case of the source's `subtype_preorder`
(`type.v:563–573`) at the same external and local contexts. -/
theorem subtype_trans (E : ExternalCtx) (L : LocalCtx) (a b c : PackedType GF)
    (hab : subtype E L a b) (hbc : subtype E L b c) :
    subtype E L a c :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.subtype_trans E L a b c hab hbc

theorem shr_type_incl (κ₁ κ₂ : Lft) (source target : PackedType GF) :
    ⊢ lft_incl G.atomicName κ₂ κ₁ -∗ type_incl source target -∗
      type_incl (sharedRef κ₁ source) (sharedRef κ₂ target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shr_type_incl κ₁ κ₂ source target

theorem shr_mono (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (source target : PackedType GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₂ κ₁) (sub : subtype E L source target) :
    subtype E L (sharedRef κ₁ source) (sharedRef κ₂ target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shr_mono E L κ₁ κ₂ source target incl sub

theorem subtype_ownership (E : ExternalCtx) (L : LocalCtx) (source target : PackedType GF)
    (sub : subtype E L source target) :
    OwnershipSubtype E L source.own target.own source.size target.size :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.subtype_ownership E L source target sub

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
