module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fracture.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Fracture a live ordinary borrow, close token-free atomic access, and
return a fractional loan before recovering the original payload on death. -/
theorem fracture_live_and_recover (φ : Qp → IProp GF) [Fractional φ] :
    ⊢ lftCtx -∗ ▷ φ 1 ={↑lftN}[∅]▷=∗ ▷ φ 1 := by
  iintro #HLft Hφ
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName (↑lftN) LawfulSet.subset_refl $$
    Hctx with ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create G.atomicName G.intersectionName κ (φ 1) _ LawfulSet.subset_refl $$
    Hctx Hφ with ⟨Hbor, Hreturn⟩
  imod bor_fracture κ φ _ LawfulSet.subset_refl $$ HLft Hbor with #Hfrac
  imod frac_bor_atomic_acc κ φ _ LawfulSet.subset_refl $$ HLft Hfrac with
    (⟨%r, Hφ, Hclose⟩ | ⟨Hd, _⟩)
  · imod Hclose $$ Hφ with _
    let half := (1 : Qp).half
    have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional half half
    rw [Qp.half_add_half] at halves
    icases halves.mp $$ Htok with ⟨Htok, Hframe⟩
    imod frac_bor_acc κ φ half _ LawfulSet.subset_refl $$ HLft Hfrac Htok with
      ⟨%loan, Hloan, Hclose⟩
    imod Hclose $$ Hloan with Htok
    ihave Htok := halves.mpr $$ [$Htok $Hframe]
    imod Hend $$ Htok with Hnext
    imodintro
    inext
    imod Hnext with Hd
    iapply Hreturn $$ Hd
  · iexfalso
    iapply lft_tok_dead G.atomicName 1 κ $$ Htok Hd

/-- End the registered lifetime before fracture. The fractured borrow can
close token-free access after death while preserving the creation receipt. -/
theorem fracture_after_death (φ : Qp → IProp GF) :
    ⊢ lftCtx -∗ ▷ φ 1 ={↑lftN}[∅]▷=∗
      ∃ κ, lft_dead G.atomicName κ ∗ fracturedBorrow κ φ ∗ ▷ φ 1 := by
  iintro #HLft Hφ
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName (↑lftN) LawfulSet.subset_refl $$
    Hctx with ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create G.atomicName G.intersectionName κ (φ 1) _ LawfulSet.subset_refl $$
    Hctx Hφ with ⟨Hbor, Hreturn⟩
  imod Hend $$ Htok with Hnext
  imodintro
  inext
  imod Hnext with #Hd
  imod bor_fracture κ φ _ LawfulSet.subset_refl $$ HLft Hbor with #Hfrac
  imod Hreturn $$ Hd with Hφ
  imod frac_bor_atomic_acc κ φ _ LawfulSet.subset_refl $$ HLft Hfrac with
    (⟨%r, Hpayload, Hclose⟩ | ⟨Hd', Hclose⟩)
  · imod Hclose $$ Hpayload with _
    imodintro
    iexists κ
    iframe Hd Hfrac Hφ
  · imod Hclose with _
    imodintro
    iexists κ
    iframe Hd' Hfrac Hφ

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
