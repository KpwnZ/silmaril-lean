module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Defs
import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.Std
open Silmaril.Semantics.Rust.RustBelt.Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem bor_na (κ : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF)
    (E : CoPset) (_hE : ↑lftN ⊆ E) :
    ⊢ bor G.atomicName G.intersectionName κ P ={E}=∗ naBorrow κ tid N P := by
  iintro Hbor
  icases (bor_unfold_idx G.atomicName G.intersectionName κ P).mp $$ Hbor with
    ⟨%backing, %i, #Hdesc, Hi⟩
  imod NonAtomicInvariant.inv_alloc (p := tid) (N := N) (E := E) $$ [Hi] with #Hinv
  · iapply later_intro $$ Hi
  imodintro
  iunfold naBorrow
  iexists backing, i
  iframe Hdesc Hinv

theorem na_bor_shorten (κ κ' : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF) :
    ⊢ lft_incl G.atomicName κ κ' -∗ naBorrow κ' tid N P -∗ naBorrow κ tid N P := by
  iunfold naBorrow, idx_bor
  iintro #Hincl ⟨%backing, %i, ⟨#Hback, Hslice⟩, Hinv⟩
  iexists backing, i
  iframe Hinv Hslice
  iapply lft_incl_trans G.atomicName κ κ' backing $$ Hincl Hback

theorem na_bor_acc (κ : Lft) (tid : NaInvPoolName) (N : Namespace) (P : IProp GF) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ⊆ E) (hNE : ↑N ⊆ E) (hNF : ↑N ⊆ F) :
    ⊢ lftCtx -∗ naBorrow κ tid N P -∗ lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F ={E}=∗
      (▷ P) ∗ NonAtomicInvariant.own tid (F \ ↑N) ∗
      (▷ P -∗ NonAtomicInvariant.own tid (F \ ↑N) ={E}=∗
        lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F) := by
  iunfold lftCtx, naBorrow
  iintro #HLft ⟨%backing, %i, #Hdesc, #Hinv⟩ Htok Hpool
  imod NonAtomicInvariant.inv_acc hNE hNF $$ Hinv Hpool with ⟨>Hi, Hpool, Hclose⟩
  imod idx_bor_acc G.atomicName G.intersectionName κ backing i P q E hE $$
    HLft Hdesc Hi Htok with ⟨HP, Hfill⟩
  imodintro
  iframe HP Hpool
  iintro HP Hpool
  imod Hfill $$ HP with ⟨Hi, Htok⟩
  imod Hclose $$ [Hi Hpool] with Hpool
  · iframe Hpool
    iapply later_intro $$ Hi
  imodintro
  iframe Htok Hpool

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
