module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
open Iris Iris.Std Iris.BI Iris.OFE Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem ownedCells_ne (l : Location) (tid : NaInvPoolName) :
    NonExpansive (fun own : Ownership GF => ownedCells l own tid) := by
  constructor
  intro n a b h
  unfold ownedCells
  exact exists_ne fun vs => sep_ne.ne .rfl (h tid vs)

private theorem bor_payload_ne (κ : Lft) :
    NonExpansive (bor (GF := GF) G.atomicName G.intersectionName κ) := by
  constructor
  intro n P Q h
  unfold bor raw_bor
  refine exists_ne fun backing => sep_ne.ne .rfl (exists_ne fun i => sep_ne.ne .rfl ?_)
  exact exists_ne fun stored =>
    sep_ne.ne (later_ne.ne (intuitionistically_ne.ne (iff_ne.ne .rfl h))) .rfl

private theorem share_formula_ne (E : CoPset) (κ : Lft) (l : Location) (tid : NaInvPoolName) (q : Qp) :
    NonExpansive (fun data : TypeData GF =>
      iprop(lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l data.1.2 tid) -∗
        lft_tok G.atomicName q κ ={E}=∗ data.2 κ tid l ∗ lft_tok G.atomicName q κ)) := by
  constructor
  intro n a b h
  refine wand_ne.ne .rfl (wand_ne.ne ?_ (wand_ne.ne .rfl ?_))
  · exact (bor_payload_ne κ).ne ((ownedCells_ne l tid).ne h.1.2)
  · exact BIFUpdate.ne.ne (sep_ne.ne (h.2 κ tid l) .rfl)

private theorem shorten_formula_ne (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    NonExpansive (fun data : TypeData GF =>
      iprop(lft_incl G.atomicName κ' κ -∗ data.2 κ tid l -∗ data.2 κ' tid l)) :=
  ⟨fun _ _ _ h => wand_ne.ne .rfl (wand_ne.ne (h.2 κ tid l) (h.2 κ' tid l))⟩

theorem type_laws_limit_preserving : LimitPreserving (TypeLaws (GF := GF)) := by
  unfold TypeLaws OwnershipHasSize
  refine .and ?_ (.and ?_ (.and ?_ ?_))
  · refine .forall _ fun κ => .forall _ fun tid => .forall _ fun l => ?_
    letI : NonExpansive (fun data : TypeData GF => data.2 κ tid l) :=
      ⟨fun _ _ _ h => h.2 κ tid l⟩
    exact limitPreserving_persistent _
  · refine .forall _ fun tid => .forall _ fun vs => ?_
    letI : NonExpansive (fun data : TypeData GF => data.1.2 tid vs) :=
      ⟨fun _ _ _ h => h.1.2 tid vs⟩
    letI : NonExpansive (fun data : TypeData GF => (iprop(⌜vs.length = data.1.1.car⌝) : IProp GF)) :=
      ⟨fun _ a b h => by
        have same : a.1.1 = b.1.1 := discrete h.1.1
        rw [same]⟩
    exact LimitPreserving.entails _ _
  · refine .forall _ fun E => .forall _ fun κ => .forall _ fun l =>
      .forall _ fun tid => .forall _ fun q => .forall _ fun _ => ?_
    letI := share_formula_ne (GF := GF) E κ l tid q
    exact limitPreserving_emp_valid _
  · refine .forall _ fun κ => .forall _ fun κ' => .forall _ fun tid => .forall _ fun l => ?_
    letI := shorten_formula_ne (GF := GF) κ κ' tid l
    exact limitPreserving_emp_valid _

theorem size_dist {a b : PackedType GF} {n : Nat} (h : a ≡{n}≡ b) : a.size = b.size := by
  change type_unpack a ≡{n}≡ type_unpack b at h
  exact congrArg DiscreteO.car (discrete h.1.1)

theorem own_ne (tid : NaInvPoolName) (vs : List Value) :
    NonExpansive (fun ty : PackedType GF => ty.own tid vs) :=
  ⟨fun _ _ _ h => h.1.2 tid vs⟩

theorem shared_ne (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    NonExpansive (fun ty : PackedType GF => ty.shared κ tid l) :=
  ⟨fun _ _ _ h => h.2 κ tid l⟩

theorem type_incl_ne : NonExpansive₂ (type_incl (GF := GF)) := by
  constructor
  intro n a a' ha b b' hb
  unfold type_incl pointeeTypeIncl
  refine sep_ne.ne ?_ (sep_ne.ne ?_ ?_)
  · rw [size_dist ha, size_dist hb]
    exact .rfl
  · exact intuitionistically_ne.ne (forall_ne fun tid => forall_ne fun vs =>
      wand_ne.ne ((own_ne tid vs).ne ha) ((own_ne tid vs).ne hb))
  · exact intuitionistically_ne.ne (forall_ne fun κ => forall_ne fun tid => forall_ne fun l =>
      wand_ne.ne ((shared_ne κ tid l).ne ha) ((shared_ne κ tid l).ne hb))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
