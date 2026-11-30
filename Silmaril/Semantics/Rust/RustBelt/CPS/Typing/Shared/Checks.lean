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

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
