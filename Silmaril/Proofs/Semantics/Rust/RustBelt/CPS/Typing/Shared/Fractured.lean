module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

instance lftAtomicBorrow_persistent (κ : Lft) (P : IProp GF) :
    Persistent (lftAtomicBorrow κ P) := by
  unfold lftAtomicBorrow
  infer_instance

theorem fracturedBorrow_persistent (κ : Lft) (φ : Qp → IProp GF) :
    Persistent (fracturedBorrow κ φ) := by
  unfold fracturedBorrow
  infer_instance

theorem bor_share_lftN (κ : Lft) (P : IProp GF) (E : CoPset) :
    ⊢ bor G.atomicName G.intersectionName κ P ={E}=∗ lftAtomicBorrow κ P := by
  iunfold bor, raw_bor, lftAtomicBorrow
  iintro ⟨%backing, #Hincl, %i, Hidx, %P', #Heq, #Hslice⟩
  imod inv_alloc lftN E (iprop(∃ q : Qp,
    indexed_borrow_own G.intersectionName backing i q .stored)) $$ [Hidx] with #Hinv
  · inext
    iexists 1
    iexact Hidx
  imodintro
  iexists backing, i
  iframe Hincl
  isplitl []
  · iexists P'
    iframe Heq Hslice
  · iexact Hinv

theorem frac_bor_shorten (κ κ' : Lft) (φ : Qp → IProp GF) :
    ⊢ lft_incl G.atomicName κ κ' -∗ fracturedBorrow κ' φ -∗ fracturedBorrow κ φ := by
  iunfold fracturedBorrow
  iintro #Hincl ⟨%ghost, %backing, #Hbacking, Hbor⟩
  iexists ghost, backing
  iframe Hbor
  iapply lft_incl_trans G.atomicName κ κ' backing $$ Hincl Hbacking

theorem bor_fracture_tok (κ : Lft) (φ : Qp → IProp GF) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (φ 1) -∗ lft_tok G.atomicName q κ ={E}=∗
      fracturedBorrow κ φ ∗ lft_tok G.atomicName q κ := by
  iunfold lftCtx
  iintro #HLft Hbor Htok
  imod bor_acc_strong G.atomicName G.intersectionName κ (φ 1) q E hE $$ HLft Hbor Htok with
    ⟨%backing, #Hincl, Hφ, Hclose⟩
  imod iOwn_alloc (F := constOF Qp) (1 : Qp) Qp.valid_one with ⟨%ghost, Hghost⟩
  -- At death an outstanding complementary token is impossible. The full
  -- fraction case recovers the original payload for the borrow's dead owner.
  ihave Hdeath : iprop(▷ (▷ fracturedPayload ghost backing φ -∗
      lft_dead G.atomicName backing ={∅}=∗ ▷ φ 1)) $$ []
  · inext
    iintro HP Hd
    imodintro
    inext
    iunfold fracturedPayload at HP
    icases HP with ⟨%r, Hφ, _, (%full | ⟨%remainder, _, Hlive⟩)⟩
    · subst r
      iexact Hφ
    · icases lft_tok_dead G.atomicName remainder backing $$ Hlive Hd with ⟨⟩
  imod Hclose $$ %(fracturedPayload ghost backing φ) Hdeath [Hφ Hghost] with ⟨Hbor, Htok⟩
  · inext
    iunfold fracturedPayload
    iexists 1
    iframe Hφ Hghost
    ileft
    ipureintro
    rfl
  imod bor_share_lftN backing (fracturedPayload ghost backing φ) E $$ Hbor with Hatomic
  imodintro
  iframe Htok
  iunfold fracturedBorrow
  iexists ghost, backing
  iframe Hincl Hatomic

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
