module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow (LocalLifetimeIncl)
open Iris Iris.Std Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem type_incl_refl (ty : PackedType GF) : ⊢ type_incl ty ty := by
  iunfold type_incl, pointeeTypeIncl
  isplitl []
  · ipureintro
    trivial
  isplitl []
  · iintro !> %tid %vs H
    iexact H
  · iintro !> %κ %tid %l H
    iexact H

theorem type_incl_trans (a b c : PackedType GF) :
    ⊢ type_incl a b -∗ type_incl b c -∗ type_incl a c := by
  iunfold type_incl, pointeeTypeIncl
  iintro ⟨%hab, #HownAB, #HshrAB⟩ ⟨%hbc, #HownBC, #HshrBC⟩
  isplitl []
  · ipureintro
    exact hab.trans hbc
  isplitl []
  · iintro !> %tid %vs Hown
    iapply HownBC $$ %tid %vs
    iapply HownAB $$ %tid %vs Hown
  · iintro !> %κ %tid %l Hshr
    iapply HshrBC $$ %κ %tid %l
    iapply HshrAB $$ %κ %tid %l Hshr

theorem subtype_refl (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) :
    subtype E L ty ty := by
  intro q
  iintro _ !> _
  iapply type_incl_refl ty

theorem subtype_trans (E : ExternalCtx) (L : LocalCtx) (a b c : PackedType GF)
    (hab : subtype E L a b) (hbc : subtype E L b c) :
    subtype E L a c := by
  intro q
  iintro HL
  have retain := persistent_entails_right (wand_entails (hab q))
  icases retain $$ HL with ⟨#Hab, HL⟩
  ihave #Hbc := hbc q $$ HL
  iintro !> #HE
  ihave Hab := Hab $$ HE
  ihave Hbc := Hbc $$ HE
  iapply type_incl_trans a b c $$ Hab Hbc

theorem shr_type_incl (κ₁ κ₂ : Lft) (source target : PackedType GF) :
    ⊢ lft_incl G.atomicName κ₂ κ₁ -∗ type_incl source target -∗
      type_incl (sharedRef κ₁ source) (sharedRef κ₂ target) :=
  Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.shr_type_incl
    κ₁ κ₂ source.toPointee target.toPointee source.size target.size

theorem shr_mono (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (source target : PackedType GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₂ κ₁) (sub : subtype E L source target) :
    subtype E L (sharedRef κ₁ source) (sharedRef κ₂ target) :=
  Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.shr_mono
    E L κ₁ κ₂ source.toPointee target.toPointee source.size target.size incl sub

theorem subtype_ownership (E : ExternalCtx) (L : LocalCtx) (source target : PackedType GF)
    (sub : subtype E L source target) :
    OwnershipSubtype E L source.own target.own source.size target.size :=
  pointee_subtype_ownership E L source.toPointee target.toPointee source.size target.size sub

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
