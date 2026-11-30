module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.AtomicAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fractured

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.Algebra Iris.BI Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem choose_fraction (budget stored : Qp) :
    ∃ loan spare residual : Qp, loan + spare = budget ∧ loan + residual = stored := by
  have half_lt (q : Qp) : q.half.val < q.val := by
    have positive := q.2
    simp only [Qp.val_half]
    grind
  by_cases order : budget.val ≤ stored.val
  · have less : budget.half < stored := Qp.lt_iff.mpr (by have := half_lt budget; grind)
    obtain ⟨residual, eq⟩ := Qp.lt_iff_exists_add.mp less
    exact ⟨budget.half, budget.half, residual, Qp.half_add_half budget, eq⟩
  · have less : stored.half < budget := Qp.lt_iff.mpr (by have := half_lt stored; grind)
    obtain ⟨spare, eq⟩ := Qp.lt_iff_exists_add.mp less
    exact ⟨stored.half, spare, stored.half, eq, Qp.half_add_half stored⟩

private noncomputable abbrev complementaryToken (κ : Lft) (stored : Qp) : IProp GF :=
  iprop(⌜stored = 1⌝ ∨ ∃ rest : Qp, ⌜stored + rest = 1⌝ ∗ lft_tok G.atomicName rest κ)

private theorem park_token (κ : Lft) (stored loan residual : Qp) (sum : loan + residual = stored) :
    complementaryToken (GF := GF) κ stored ∗ lft_tok G.atomicName loan κ ⊢
      complementaryToken κ residual := by
  iintro ⟨(%full | ⟨%rest, %eq, Hrest⟩), Hloan⟩
  · iright
    iexists loan
    iframe Hloan
    ipureintro
    apply Qp.ext_iff.mpr
    simp only [Qp.val_add, Qp.val_one] at *
    grind
  · iright
    iexists (loan + rest)
    isplitr [Hloan Hrest]
    · ipureintro
      apply Qp.ext_iff.mpr
      simp only [Qp.val_add, Qp.val_one] at *
      grind
    · iapply ((lft_tok_fractional G.atomicName κ).fractional loan rest).mpr
      iframe Hloan Hrest

private theorem recover_token (κ : Lft) (stored loan : Qp) (valid : (stored + loan).val ≤ 1) :
    complementaryToken (GF := GF) κ stored ⊢
      lft_tok G.atomicName loan κ ∗ complementaryToken κ (stored + loan) := by
  iintro (%full | ⟨%rest, %eq, Hrest⟩)
  · have impossible : False := by
      have positive := loan.2
      simp only [Qp.val_add, Qp.val_one, full] at valid
      grind
    exact impossible.elim
  · by_cases same : loan = rest
    · subst rest
      iframe Hrest
      ileft
      ipureintro
      exact eq
    · have less : loan < rest := Qp.lt_iff.mpr (by
        have neq : loan.val ≠ rest.val := fun h => same (Qp.ext_iff.mpr h)
        simp only [Qp.val_add] at eq valid
        grind)
      obtain ⟨remaining, sum⟩ := Qp.lt_iff_exists_add.mp less
      have split := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional loan remaining
      rw [sum] at split
      icases split.mp $$ Hrest with ⟨Hloan, Hrest⟩
      iframe Hloan
      iright
      iexists remaining
      iframe Hrest
      ipureintro
      apply Qp.ext_iff.mpr
      simp only [Qp.val_add, Qp.val_one] at *
      grind

omit [TypeG GF] in
private theorem split_payload (φ : Qp → IProp GF) [Fractional φ] {stored loan residual : Qp}
    (sum : loan + residual = stored) :
    (▷ φ stored) ⊢ (▷ φ loan) ∗ (▷ φ residual) := by
  rw [← sum]
  exact (later_mono (Fractional.fractional loan residual).mp).trans later_sep.mp

private theorem ghost_split (g : GName) (q r : Qp) :
    iOwn (GF := GF) (F := constOF Qp) g (q + r) ⊣⊢
      iOwn (F := constOF Qp) g q ∗ iOwn (F := constOF Qp) g r :=
  iOwn_op

theorem frac_bor_acc (κ : Lft) (φ : Qp → IProp GF) [Fractional φ] (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ fracturedBorrow κ φ -∗ lft_tok G.atomicName q κ ={E}=∗
      ∃ loan : Qp, (▷ φ loan) ∗ (▷ φ loan ={E}=∗ lft_tok G.atomicName q κ) := by
  letI : Inhabited Qp := ⟨1⟩
  iunfold fracturedBorrow
  iintro #HLft ⟨%ghost, %backing, #Hincl, #Hatomic⟩ Htok
  imod lft_incl_acc G.atomicName κ backing q E hE $$ Hincl Htok with
    ⟨%backingQ, Htok, Hrecover⟩
  have halves := (lft_tok_fractional (GF := GF) G.atomicName backing).fractional backingQ.half backingQ.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Htok with ⟨Hopen, Hbudget⟩
  imod at_bor_acc_tok backing (fracturedPayload ghost backing φ) backingQ.half E hE $$
    HLft Hatomic Hopen with ⟨HP, Hclose⟩
  iunfold fracturedPayload at HP
  icases HP with ⟨%stored, Hφ, >Hghost, Hcomp⟩
  obtain ⟨loan, spare, residual, budgetEq, payloadEq⟩ := choose_fraction backingQ.half stored
  have budgetParts := (lft_tok_fractional (GF := GF) G.atomicName backing).fractional loan spare
  have ghostParts := ghost_split (GF := GF) ghost loan residual
  rw [budgetEq] at budgetParts
  rw [payloadEq] at ghostParts
  icases budgetParts.mp $$ Hbudget with ⟨Hpark, Hspare⟩
  icases split_payload φ payloadEq $$ Hφ with ⟨Hloan, Hφ⟩
  icases ghostParts.mp $$ Hghost with ⟨HloanGhost, Hghost⟩
  imod Hclose $$ [Hφ Hghost Hcomp Hpark] with Hopen
  · inext
    iunfold fracturedPayload
    iexists residual
    iframe Hφ Hghost
    iapply park_token backing stored loan residual payloadEq
    iframe Hcomp Hpark
  imodintro
  iexists loan
  iframe Hloan
  iintro Hloan
  -- Another loan may have changed the stored amount. Its ghost fraction
  -- bounds the sum with our returned loan and guarantees our token is parked.
  imod at_bor_acc_tok backing (fracturedPayload ghost backing φ) backingQ.half E hE $$
    HLft Hatomic Hopen with ⟨HP, Hclose⟩
  iunfold fracturedPayload at HP
  icases HP with ⟨%current, Hφ, >Hghost, >Hcomp⟩
  ihave #Hvalid := iOwn_cmraValid_op (F := constOF Qp) $$ [$Hghost $HloanGhost]
  icases internalCmraValid_discrete $$ Hvalid with %valid
  have bound : (current + loan).val ≤ 1 := valid
  icases recover_token backing current loan bound $$ Hcomp with ⟨Htok, Hcomp⟩
  imod Hclose $$ [Hφ Hloan Hghost HloanGhost Hcomp] with Hopen
  · inext
    iunfold fracturedPayload
    iexists (current + loan)
    isplitl [Hφ Hloan]
    · iapply (Fractional.fractional current loan).mpr
      iframe Hφ Hloan
    isplitl [Hghost HloanGhost]
    · iapply (ghost_split ghost current loan).mpr
      iframe Hghost HloanGhost
    iexact Hcomp
  iapply Hrecover
  iapply halves.mpr
  iframe Hopen
  iapply budgetParts.mpr
  iframe Htok Hspare

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
