module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyLayout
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
    (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E) (hF : shrLocsE l 2 ⊆ F) :
    ⊢ lftCtx -∗ integerShared κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l 1) ∗
          (▷ integerCellsAt l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l 1) -∗
            (▷ integerCellsAt l r tid) ={E}=∗ NonAtomicInvariant.own tid F ∗
              lft_tok G.atomicName q κ) :=
  copy_layout_shr_acc integerCopyLayout κ tid l q E F hE hF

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
