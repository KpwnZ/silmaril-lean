module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.FracAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Integer
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)
attribute [local instance] integerOwnership_persistent

theorem integer_copy_shr_acc (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E) (_hF : shrLocsE l 2 ⊆ F) :
    ⊢ lftCtx -∗ integerShared κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l 1) ∗
          (▷ integerCellsAt l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l 1) -∗
            (▷ integerCellsAt l r tid) ={E}=∗ NonAtomicInvariant.own tid F ∗
              lft_tok G.atomicName q κ) := by
  iunfold integerShared
  iintro #HLft ⟨%vs, Hfrac, #Hown⟩ Hpool Htok
  have sub : F \ shrLocsE l 1 ⊆ F := LawfulSet.diff_subset_left
  icases NonAtomicInvariant.own_acc sub $$ Hpool with ⟨Hpool, HpoolClose⟩
  have hLft : ↑lftN ⊆ E := LawfulSet.subset_trans LawfulSet.union_subset_left hE
  letI : Fractional (fun r => mapstoVec (GF := GF) l r vs) := mapstoVec_fractional l vs
  imod frac_bor_acc κ (fun r => mapstoVec l r vs) q E hLft $$ HLft Hfrac Htok with
    ⟨%r, Hcells, Hclose⟩
  have halves := (mapstoVec_fractional (GF := GF) l vs).fractional r.half r.half
  rw [Qp.half_add_half] at halves
  have split := (later_mono halves.mp).trans later_sep.mp
  icases split $$ Hcells with ⟨Hloan, Hreserve⟩
  imodintro
  iexists r.half
  iframe Hpool
  isplitl [Hloan]
  · inext
    iunfold integerCellsAt
    iexists vs
    iframe Hloan Hown
  iintro Hpool Hloan
  iunfold integerCellsAt at Hloan
  icases Hloan with ⟨%ws, Hloan, Hown'⟩
  ihave Hlen : iprop(▷ ⌜vs.length = ws.length⌝) $$ [Hown']
  · inext
    ihave %left := integer_ownership_has_size tid vs $$ Hown
    ihave %right := integer_ownership_has_size tid ws $$ Hown'
    ipureintro
    exact left.trans right.symm
  imod Hlen with %len
  ihave Hpool := HpoolClose $$ Hpool
  iframe Hpool
  iapply Hclose
  inext
  have combine := (mapstoVec_op (GF := GF) l r.half r.half len).mp.trans and_elim_r
  rw [Qp.half_add_half] at combine
  iapply combine
  iframe Hreserve Hloan

theorem wp_integer_shared_read (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E) (hF : shrLocsE l 2 ⊆ F) :
    ⊢ lftCtx -∗ integerShared κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ -∗
        WP (Expr.read .na1 (.lit (.loc l))) @ E {{ v,
          integerOwnership tid [v] ∗ NonAtomicInvariant.own tid F ∗ lft_tok G.atomicName q κ }} := by
  iintro #HLft Hshr Hpool Htok
  iapply fupd_wp
  imod integer_copy_shr_acc κ tid l q E F hE hF $$ HLft Hshr Hpool Htok with
    ⟨%r, Hpool, Hloan, Hclose⟩
  iunfold integerCellsAt at Hloan
  icases Hloan with ⟨%vs, Hcells, Hown⟩
  iunfold integerOwnership at Hown
  imod Hown with %shape
  obtain ⟨z, rfl⟩ := shape
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  iapply wp_fupd
  ihave Hwp := wp_read_na (GF := GF) E l r (.lit (.int z)) $$ Hcell
  iapply wp_wand $$ Hwp
  iintro %v ⟨%eq, Hcell⟩
  subst v
  imod Hclose $$ Hpool [Hcell] with ⟨Hpool, Htok⟩
  · inext
    iunfold integerCellsAt
    iexists [.lit (.int z)]
    iunfold mapstoVec, integerOwnership
    iframe Hcell
    isplitl []
    · iunfold mapstoVec
      itrivial
    · ipureintro
      exact ⟨z, rfl⟩
  imodintro
  iframe Hpool Htok
  iunfold integerOwnership
  ipureintro
  exact ⟨z, rfl⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
