module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Contractive
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.WellFormed

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Iris.OFE Lifetime Shared
open Borrow (LocalLifetimeIncl)
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem dist_typeDist2 {n : Nat} {a b : PackedType GF} (h : a ≡{n}≡ b) : typeDist2 n a b :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.dist_typeDist2 h

theorem typeDist2_distLater {n : Nat} {a b : PackedType GF} (h : typeDist2 n a b) : DistLater n a b :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.typeDist2_distLater h

theorem distLater_typeDist2Later {n : Nat} {a b : PackedType GF} (h : DistLater n a b) :
    typeDist2Later n a b :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.distLater_typeDist2Later h

theorem type_contractive_type_ne {T : PackedType GF → PackedType GF} (h : TypeContractive T) :
    TypeNonExpansive T :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_contractive_type_ne h

theorem type_contractive_ne {T : PackedType GF → PackedType GF} (h : TypeContractive T) :
    NonExpansive T :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_contractive_ne h

theorem type_2_contractive {T : PackedType GF → PackedType GF} (h : TypeContractive T) :
    Contractive (Nat.repeat T 2) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.type_2_contractive h

theorem shr_type_contractive (κ : Lft) : TypeContractive (sharedRef (GF := GF) κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shr_type_contractive κ

theorem ty_outlives_E_elctx_sat (E : ExternalCtx) (L : LocalCtx)
    (ty : PackedType GF) (wf : TyWf ty) (α β : Lft)
    (hsub : List.Subperm (ty_outlives_E wf β) E)
    (hincl : LocalLifetimeIncl (GF := GF) E L α β) :
    ExternalCtxSat (GF := GF) E L (ty_outlives_E wf α) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.ty_outlives_E_elctx_sat E L ty wf α β hsub hincl

/-- Frozen `type_fixpoint` (`fixpoint.v:10–18`). -/
noncomputable def type_fixpoint (T : PackedType GF → PackedType GF) (h : TypeContractive T) :
    PackedType GF :=
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat T 2) := type_2_contractive h
  fixpointK 2 T

theorem type_fixpoint_unfold (T : PackedType GF → PackedType GF) (h : TypeContractive T) :
    type_fixpoint T h = T (type_fixpoint T h) :=
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat T 2) := type_2_contractive h
  fixpointK_unfold 2 T

/-- Frozen `type_fixpoint_wf` (`fixpoint.v:20–38`). -/
noncomputable def type_fixpoint_wf (T : PackedType GF → PackedType GF) (h : TypeContractive T)
    (wf : ∀ ty, TyWf ty → TyWf (T ty)) : TyWf (type_fixpoint T h) :=
  let ty := type_fixpoint T h
  let lfts := (wf ty ⟨[], []⟩).lfts
  ⟨lfts, (wf ty ⟨lfts, []⟩).wfE⟩

def eqtype (E : ExternalCtx) (L : LocalCtx) (a b : PackedType GF) : Prop :=
  subtype E L a b ∧ subtype E L b a

theorem fixpoint_unfold_eqtype (E : ExternalCtx) (L : LocalCtx)
    (T : PackedType GF → PackedType GF) (h : TypeContractive T) :
    eqtype E L (type_fixpoint T h) (T (type_fixpoint T h)) := by
  rw [← type_fixpoint_unfold T h]
  exact ⟨subtype_refl E L _, subtype_refl E L _⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
