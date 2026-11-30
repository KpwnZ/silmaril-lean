module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.BI Iris.Algebra Auth Iris.ProofMode

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
local bi (IProp GF)

private theorem smaller_fraction (q q' : Qp) : ∃ p : Qp, p < q ∧ p < q' := by
  have half_lt (r : Qp) : r.half < r := by
    rw [Qp.lt_iff, Qp.val_half]
    have hr := r.property
    grind
  by_cases h : q ≤ q'
  · refine ⟨q.half, half_lt q, ?_⟩
    have hh := Qp.lt_iff.mp (half_lt q)
    rw [Qp.lt_iff]
    rw [Qp.le_iff] at h
    grind
  · refine ⟨q'.half, ?_, half_lt q'⟩
    have hh := Qp.lt_iff.mp (half_lt q')
    rw [Qp.lt_iff]
    rw [Qp.le_iff] at h
    grind

theorem lft_intersect_acc (γa : GName) (κ κ' : Lft) (q q' : Qp) :
    ⊢ lft_tok (GF := GF) γa q κ -∗ lft_tok γa q' κ' -∗
      ∃ p : Qp, lft_tok γa p (lft_intersect κ κ') ∗
        (lft_tok γa p (lft_intersect κ κ') -∗ lft_tok γa q κ ∗ lft_tok γa q' κ') := by
  obtain ⟨p, hq, hq'⟩ := smaller_fraction q q'
  obtain ⟨r, rfl⟩ := Qp.lt_iff_exists_add.mp hq
  obtain ⟨r', rfl⟩ := Qp.lt_iff_exists_add.mp hq'
  have hs := lft_tok_sep (GF := GF) γa p κ κ'
  have hl := (lft_tok_fractional (GF := GF) γa κ).fractional p r
  have hr := (lft_tok_fractional (GF := GF) γa κ').fractional p r'
  iintro Htok Htok'
  icases hl.mp $$ Htok with ⟨Hl, Hr⟩
  icases hr.mp $$ Htok' with ⟨Hl', Hr'⟩
  iexists p
  isplitl [Hl Hl']
  · iapply hs.mp
    iframe Hl Hl'
  · iintro Htok
    icases hs.mpr $$ Htok with ⟨Hl, Hl'⟩
    isplitl [Hl Hr]
    · iapply hl.mpr
      iframe Hl Hr
    · iapply hr.mpr
      iframe Hl' Hr'

variable {hlc : HasLC} [InvGS_gen hlc GF]

theorem lft_intersect_incl_l (γa : GName) (κ κ' : Lft) :
    ⊢ lft_incl (GF := GF) γa (lft_intersect κ κ') κ := by
  unfold lft_incl
  iintro !>
  isplitl []
  · iintro %q Htok
    have h := lft_tok_sep (GF := GF) γa q κ κ'
    icases h.mpr $$ Htok with ⟨Hleft, Hright⟩
    imodintro
    iexists q
    iframe Hleft
    iintro Hleft
    imodintro
    iapply h.mp
    iframe Hleft Hright
  · iintro Hd
    imodintro
    iapply (lft_dead_or γa κ κ').mp
    ileft
    iexact Hd

theorem lft_incl_glb (γa : GName) (κ κ' κ'' : Lft) :
    ⊢ lft_incl (GF := GF) γa κ κ' -∗ lft_incl γa κ κ'' -∗
      lft_incl γa κ (lft_intersect κ' κ'') := by
  unfold lft_incl
  iintro ⟨#Hl, #Hdl⟩ ⟨#Hr, #Hdr⟩ !>
  isplitl []
  · iintro %q Htok
    icases (lft_tok_fractional (GF := GF) γa κ).fractional q.half q.half |>.mp $$
      [Htok] with ⟨Htok, Htok'⟩
    · rw [Qp.half_add_half]
      iexact Htok
    imod Hl $$ %q.half Htok with ⟨%p, Hleft, Hback⟩
    imod Hr $$ %q.half Htok' with ⟨%p', Hright, Hback'⟩
    icases lft_intersect_acc γa κ' κ'' p p' $$ Hleft Hright with ⟨%r, Htok, Hsplit⟩
    imodintro
    iexists r
    iframe Htok
    iintro Htok
    icases Hsplit $$ Htok with ⟨Hleft, Hright⟩
    imod Hback $$ Hleft with Htok
    imod Hback' $$ Hright with Htok'
    imodintro
    have h := (lft_tok_fractional (GF := GF) γa κ).fractional q.half q.half
    rw [Qp.half_add_half] at h
    iapply h.mpr
    iframe Htok Htok'
  · iintro Hdead
    icases (lft_dead_or γa κ' κ'').mpr $$ Hdead with (Hleft | Hright)
    · iapply Hdl $$ Hleft
    · iapply Hdr $$ Hright

theorem lft_intersect_incl_r (γa : GName) (κ κ' : Lft) :
    ⊢ lft_incl (GF := GF) γa (lft_intersect κ κ') κ' := by
  unfold lft_intersect
  rw [disjUnion_comm]
  exact lft_intersect_incl_l γa κ' κ

attribute [local instance] lft_incl_persistent

theorem lft_intersect_mono (γa : GName) (κ₁ κ₁' κ₂ κ₂' : Lft) :
    ⊢ lft_incl (GF := GF) γa κ₁ κ₁' -∗ lft_incl γa κ₂ κ₂' -∗
      lft_incl γa (lft_intersect κ₁ κ₂) (lft_intersect κ₁' κ₂') := by
  iintro #Hl #Hr
  iapply lft_incl_glb γa (lft_intersect κ₁ κ₂) κ₁' κ₂' $$ [] []
  · iapply lft_incl_trans γa (lft_intersect κ₁ κ₂) κ₁ κ₁' $$ [] Hl
    iapply lft_intersect_incl_l (GF := GF) γa κ₁ κ₂
  · iapply lft_incl_trans γa (lft_intersect κ₁ κ₂) κ₂ κ₂' $$ [] Hr
    iapply lft_intersect_incl_r (GF := GF) γa κ₁ κ₂

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
