module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

omit [TypeG GF] in
private theorem translate_later (P Q : IProp GF) :
    ⊢ (▷ □ (P ↔ Q)) -∗ (▷ P) -∗ ▷ Q := by
  iintro #Heq HP
  inext
  icases intuitionistically_elim $$ Heq with ⟨#Hto, _⟩
  iapply Hto $$ HP

omit [TypeG GF] in
private theorem translate_later_back (P Q : IProp GF) :
    ⊢ (▷ □ (P ↔ Q)) -∗ (▷ Q) -∗ ▷ P := by
  iintro #Heq HQ
  inext
  icases intuitionistically_elim $$ Heq with ⟨_, #Hfrom⟩
  iapply Hfrom $$ HQ

theorem at_bor_acc_tok (κ : Lft) (P : IProp GF) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ lftAtomicBorrow κ P -∗ lft_tok G.atomicName q κ ={E,E \ ↑lftN}=∗
      ▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ lft_tok G.atomicName q κ) := by
  iunfold lftCtx, lftAtomicBorrow
  iintro #Hctx ⟨%backing, %i, #Hincl, ⟨%P', #Heq, #Hslice⟩, #Hinv⟩ Htok
  imod lft_incl_acc G.atomicName κ backing q E hE $$ Hincl Htok with
    ⟨%q', Htok, Hrecover⟩
  -- Keep a positive index fraction in the invariant while management opens.
  imod inv_acc hE $$ Hinv with ⟨>⟨%r, Hidx⟩, Hclose⟩
  have halves := indexed_stored_fractional (GF := GF) G.intersectionName backing i r.half r.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Hidx with ⟨Hidx, Hreserve⟩
  imod Hclose $$ [Hreserve] with _
  · inext
    iexists r.half
    iexact Hreserve
  imod raw_idx_bor_atomic_acc_tok G.atomicName G.intersectionName backing i P' r.half q' E hE $$
    Hctx Hslice Hidx Htok with ⟨HP, Hfill⟩
  ihave HP := translate_later P' P $$ Heq HP
  imodintro
  iframe HP
  iintro HP
  ihave HP := translate_later_back P' P $$ Heq HP
  imod Hfill $$ HP with ⟨Hidx, Htok⟩
  imod inv_acc hE $$ Hinv with ⟨>⟨%s, Hreserve⟩, Hclose⟩
  imod Hclose $$ [Hidx Hreserve] with _
  · inext
    iexists (r.half + s)
    iapply (indexed_stored_fractional G.intersectionName backing i r.half s).mpr
    iframe Hidx Hreserve
  iapply Hrecover $$ Htok

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
