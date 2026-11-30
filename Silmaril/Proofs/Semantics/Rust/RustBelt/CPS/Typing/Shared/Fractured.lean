module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
import Silmaril.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Thms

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

theorem bor_fracture (κ : Lft) (φ : Qp → IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (φ 1) ={E}=∗ fracturedBorrow κ φ := by
  iunfold lftCtx
  iintro #HLft Hbor
  imod iOwn_alloc (F := constOF Qp) (1 : Qp) Qp.valid_one with ⟨%ghost, Hghost⟩
  imod bor_acc_atomic_strong G.atomicName G.intersectionName κ (φ 1) E hE $$ HLft Hbor with
    (⟨%backing, #Hincl, Hφ, Hclose⟩ | ⟨Hd, Hclose⟩)
  · -- Death rules out a complementary live token and recovers the full
    -- original payload through the replacement's empty-mask obligation.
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
    imod Hclose $$ %(fracturedPayload ghost backing φ) Hdeath [Hφ Hghost] with Hbor
    · inext
      iunfold fracturedPayload
      iexists 1
      iframe Hφ Hghost
      ileft
      ipureintro
      rfl
    imod bor_share_lftN backing (fracturedPayload ghost backing φ) E $$ Hbor with Hatomic
    imodintro
    iunfold fracturedBorrow
    iexists ghost, backing
    iframe Hincl Hatomic
  · imod Hclose with _
    imod bor_fake G.atomicName G.intersectionName κ (fracturedPayload ghost κ φ) E hE $$
      HLft Hd with Hbor
    imod bor_share_lftN κ (fracturedPayload ghost κ φ) E $$ Hbor with Hatomic
    imodintro
    iunfold fracturedBorrow
    iexists ghost, κ
    iframe Hatomic
    iapply lft_incl_refl (GF := GF) G.atomicName κ

theorem bor_fracture_tok (κ : Lft) (φ : Qp → IProp GF) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (φ 1) -∗ lft_tok G.atomicName q κ ={E}=∗
      fracturedBorrow κ φ ∗ lft_tok G.atomicName q κ := by
  iintro HLft Hbor Htok
  imod bor_fracture κ φ E hE $$ HLft Hbor with Hfrac
  imodintro
  iframe Hfrac Htok

theorem frac_bor_atomic_acc (κ : Lft) (φ : Qp → IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ fracturedBorrow κ φ ={E,E \ ↑lftN}=∗
      (∃ r : Qp, ▷ φ r ∗ (▷ φ r ={E \ ↑lftN,E}=∗ True)) ∨
      (lft_dead G.atomicName κ ∗ |={E \ ↑lftN,E}=> True) := by
  letI : Inhabited Qp := ⟨1⟩
  iunfold lftCtx, fracturedBorrow
  iintro #HLft ⟨%ghost, %backing, #Hincl, #Hatomic⟩
  ihave #Hat : at_bor G.atomicName G.intersectionName backing lftN (fracturedPayload ghost backing φ) $$ []
  · iunfold lftAtomicBorrow at Hatomic
    icases Hatomic with ⟨%key, %i, #Hlive, #Hdesc, #Hinv⟩
    unfold at_bor
    iexists key, i
    isplitl []
    · unfold idx_bor
      iframe Hlive Hdesc
    · iright
      iframe Hinv
      ipureintro
      rfl
  imod at_bor_acc_lftN G.atomicName G.intersectionName backing (fracturedPayload ghost backing φ)
    E hE $$ HLft Hat with (⟨HP, Hclose⟩ | ⟨Hd, Hclose⟩)
  · iunfold fracturedPayload at HP
    icases HP with ⟨%r, Hφ, Hghost, Hcomp⟩
    imodintro
    ileft
    iexists r
    iframe Hφ
    iintro Hφ
    iapply Hclose
    inext
    unfold fracturedPayload
    iexists r
    iframe Hφ Hghost Hcomp
  · imod Hclose with Hdone
    imod lft_incl_dead G.atomicName κ backing E hE $$ Hincl Hd with Hd
    imod fupd_mask_subseteq (LawfulSet.diff_subset_left (s₁ := E) (s₂ := ↑lftN)) with Hmask
    imodintro
    iright
    iframe Hd
    imod Hmask with _
    imodintro
    iexact Hdone

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
