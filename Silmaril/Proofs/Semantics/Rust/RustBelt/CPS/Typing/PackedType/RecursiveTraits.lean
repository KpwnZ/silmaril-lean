module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Iris Iris.Std Iris.BI Iris.OFE Lifetime Shared

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem send_limit_preserving : LimitPreserving (Send (GF := GF)) := by
  unfold Send
  refine .forall _ fun sender => .forall _ fun receiver => .forall _ fun vs => ?_
  exact LimitPreserving.entails (fun ty : PackedType GF => ty.own sender vs)
    (fun ty => ty.own receiver vs)

theorem sync_limit_preserving : LimitPreserving (Sync (GF := GF)) := by
  unfold Sync
  refine .forall _ fun κ => .forall _ fun sender => .forall _ fun receiver => .forall _ fun l => ?_
  exact LimitPreserving.entails (fun ty : PackedType GF => ty.shared κ sender l)
    (fun ty => ty.shared κ receiver l)

theorem ty_of_st_sync (layout : FracturedCopyLayout GF)
    (send : Send (packPointee (copyLayoutSharing layout) layout.size layout.own_size)) :
    Sync (packPointee (copyLayoutSharing layout) layout.size layout.own_size) := by
  intro κ sender receiver l
  change fracturedShared layout.own κ sender l ⊢ fracturedShared layout.own κ receiver l
  unfold fracturedShared
  iintro ⟨%vs, Hcells, Hown⟩
  iexists vs
  iframe Hcells
  inext
  have move : layout.own sender vs ⊢ layout.own receiver vs := send sender receiver vs
  iapply move $$ Hown

theorem shr_send (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Send (sharedRef κ ty) := by
  intro sender receiver vs
  change shrOwnership (ty.shared κ) sender vs ⊢ shrOwnership (ty.shared κ) receiver vs
  unfold shrOwnership
  split
  · exact sync κ sender receiver _
  · exact .rfl

theorem shr_sync (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Sync (sharedRef κ ty) := by
  unfold sharedRef sharedReference
  apply ty_of_st_sync
  exact shr_send κ ty sync

theorem bool_send : Send (boolPacked (GF := GF)) :=
  fun _ _ _ => .rfl

theorem bool_sync : Sync (boolPacked (GF := GF)) :=
  ty_of_st_sync boolLayout bool_send

private theorem fixpoint_trait (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (trait : PackedType GF → Prop) (seed : trait boolPacked)
    (step : ∀ ty, trait ty → trait (T ty)) (complete : LimitPreserving trait) :
    trait (type_fixpoint T guard) := by
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat T 2) := type_2_contractive guard
  exact fixpointK_ind 2 T trait (fun _ _ eq h => eq ▸ h) boolPacked seed step complete

theorem fixpoint_send (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, Send ty → Send (T ty)) : Send (type_fixpoint T guard) :=
  fixpoint_trait T guard Send bool_send step send_limit_preserving

theorem fixpoint_sync (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, Sync ty → Sync (T ty)) : Sync (type_fixpoint T guard) :=
  fixpoint_trait T guard Sync bool_sync step sync_limit_preserving

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
