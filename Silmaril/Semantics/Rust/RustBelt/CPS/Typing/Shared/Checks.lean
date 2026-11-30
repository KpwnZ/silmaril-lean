module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

-- Sharing returns the lent half-token. Rejoin the full token, end the
-- lifetime, and recover the owner payload while the shared assertion persists.
private theorem integer_share_end_recover (tid : NaInvPoolName) (l : Location) (z : Int) :
    ⊢ lftCtx -∗ (▷ mapstoVec l 1 [Value.lit (.int z)]) ={⊤}[∅]▷=∗
      ∃ κ : Lft, integerShared (lft_intersect κ κ) tid l ∗
        lft_dead G.atomicName κ ∗ ▷ ownedCells l integerOwnership tid := by
  iintro #HLft Hcells
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  have hTop : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ hTop $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) ⊤ hTop $$
    Hctx [Hcells] with ⟨Hbor, Hreclaim⟩
  · inext
    iunfold ownedCells
    iexists [Value.lit (.int z)]
    iframe Hcells
    iunfold integerOwnership
    ipureintro
    exact ⟨z, rfl⟩
  have halves : lft_tok (GF := GF) G.atomicName 1 κ ⊣⊢
      lft_tok G.atomicName (1 : Qp).half κ ∗ lft_tok G.atomicName (1 : Qp).half κ :=
    fractional_half (Φ := fun q => lft_tok (GF := GF) G.atomicName q κ)
      (q := (1 : Qp)) (ioΦ := .in) (ioq := .in)
  icases halves.mp $$ Htok with ⟨Htok, Hframe⟩
  imod integer_share κ tid l (1 : Qp).half ⊤ hTop $$ HLft Hbor Htok with ⟨#Hshared, Htok⟩
  ihave Htok := halves.mpr $$ [$Htok $Hframe]
  ihave #Hincl := lft_intersect_incl_l (GF := GF) G.atomicName κ κ
  ihave #Hshort := integer_shr_mono κ (lft_intersect κ κ) tid l $$ Hincl Hshared
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName κ) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl hTop
    iapply Hend $$ Htok
  imod Hdeath with Hnext
  imodintro
  inext
  imod Hnext with #Hd
  imod Hreclaim $$ Hd with HP
  imodintro
  iexists κ
  iframe Hshort Hd HP

-- The second loan changes the stored fraction while the first is outstanding.
-- Closing the first against that new fraction still permits exact recovery.
private theorem integer_frac_two_loans (κ : Lft) (l : Location) (z : Int) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ fracturedBorrow κ (fun r => mapstoVec l r [.lit (.int z)]) -∗
      lft_tok G.atomicName q κ ={E}=∗ lft_tok G.atomicName q κ := by
  let vs := [Value.lit (.int z)]
  letI : Fractional (fun r => mapstoVec (GF := GF) l r vs) := mapstoVec_fractional l vs
  iintro #HLft #Hfrac Htok
  have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Htok with ⟨Htok1, Htok2⟩
  imod frac_bor_acc κ (fun r => mapstoVec l r vs) q.half E hE $$ HLft Hfrac Htok1 with
    ⟨%_, Hcells1, Hclose1⟩
  imod frac_bor_acc κ (fun r => mapstoVec l r vs) q.half E hE $$ HLft Hfrac Htok2 with
    ⟨%_, Hcells2, Hclose2⟩
  imod Hclose1 $$ Hcells1 with Htok1
  imod Hclose2 $$ Hcells2 with Htok2
  imodintro
  iapply halves.mpr
  iframe Htok1 Htok2

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
