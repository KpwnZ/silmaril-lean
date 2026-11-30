module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Iris.Std Iris.ProgramLogic Iris.ProofMode Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Start with a one-cell box, create the unique reference, and perform a
typed write. The instruction returns the reference and the blocked box. -/
theorem borrow_assign (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Value) :
    ⊢ typedInstruction E L [.hasty p.toExpr (boxOwnership 1 own), .hasty rhs.toExpr own]
      (.write .na1 p.toExpr rhs.toExpr)
      (fun _ => [.hasty p.toExpr (uniqOwnership κ own), .blocked p.toExpr κ (boxOwnership 1 own)]) := by
  unfold typedInstruction
  iintro %tid #Hctx #HE Hpool Hlocal Hinput
  iapply fupd_wp
  ieval (simp only [typeCtx]) at Hinput
  icases Hinput with ⟨Hbox, Hrhs, _⟩
  have hborrow := tctx_borrow E L p.toExpr 1 1 own κ tid 1
  rw [own_ptr_box, local_ctx_at_one] at hborrow
  imod hborrow $$ Hctx HE Hlocal [Hbox] with ⟨Hlocal, Hborrowed⟩
  · simp only [typeCtx]
    iframe Hbox
  ieval (simp only [typeCtx]) at Hborrowed
  icases Hborrowed with ⟨Huniq, Hblocked, _⟩
  have hwrite := type_assign_uniq_instr E L κ own sized alive p rhs
  unfold typedInstruction at hwrite
  ihave Hwrite := hwrite $$ %tid Hctx HE Hpool Hlocal [Huniq Hrhs]
  · simp only [typeCtx]
    iframe Huniq Hrhs
  imodintro
  iapply wp_wand_r $$ [$Hwrite Hblocked]
  iintro %_ ⟨Hpool, Hlocal, Hrest⟩
  ieval (simp only [typeCtx]) at Hrest
  icases Hrest with ⟨Huniq, _⟩
  simp only [typeCtx]
  iframe Hpool Hlocal Huniq Hblocked

/-- Allocate a fresh singleton, borrow an existing box at that lifetime,
end the singleton and recover the same hasty box entry. -/
theorem borrow_end_unblock (tid : NaInvPoolName) (p : Expr) (size : Nat) (own : Ownership GF) :
    ⊢ lftCtx -∗ typeCtx tid [.hasty p (boxOwnership size own)] ={⊤}[∅]▷=∗
      typeCtx tid [.hasty p (boxOwnership size own)] := by
  iintro #Hctx Hbox
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    [Hctx] with ⟨%a, Htok, #Hend⟩
  · iunfold lftCtx at Hctx
    iexact Hctx
  let κ : Lft := {a}
  have hborrow := tctx_borrow [] [] p size size own κ tid (1 : Qp).half
  rw [own_ptr_box] at hborrow
  imod hborrow $$ Hctx [] [] Hbox with ⟨_, Hborrowed⟩
  · unfold externalCtx
    itrivial
  · unfold localCtxAt
    itrivial
  ieval (simp only [typeCtx]) at Hborrowed
  icases Hborrowed with ⟨_, Hblocked, _⟩
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName κ) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  imod Hdeath with Hnext
  imodintro
  inext
  imod Hnext with Hd
  iapply unblock_tctx_head tid p κ (boxOwnership size own) [] $$ Hd [Hblocked]
  simp only [typeCtx]
  iframe Hblocked

/-- Reborrow a unique reference made from a box, end the extra lifetime,
and recover the original unique reference with its full token. -/
theorem reborrow_uniq_end_restore (tid : NaInvPoolName) (p : Expr)
    (size : Nat) (own : Ownership GF) :
    ⊢ lftCtx -∗ typeCtx tid [.hasty p (boxOwnership size own)] ={⊤}[∅]▷=∗
      ∃ parent : Lft, lft_tok G.atomicName 1 parent ∗
        typeCtx tid [.hasty p (uniqOwnership parent own), .blocked p parent (boxOwnership size own)] := by
  iintro #Hctx Hbox
  ihave #Hregistry : recursive_lifetime_ctx G.atomicName G.intersectionName $$ [Hctx]
  · iunfold lftCtx at Hctx
    iexact Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    Hregistry with ⟨%a, Hparent, _⟩
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    Hregistry with ⟨%b, Hextra, #Hend⟩
  let parent : Lft := {a}
  let extra : Lft := {b}
  let shorter := lft_intersect parent extra
  let originalOwner := TypeCtxEntry.blocked p parent (boxOwnership size own)
  have hborrow := tctx_borrow [] [] p size size own parent tid 1
  rw [own_ptr_box] at hborrow
  imod hborrow $$ Hctx [] [] Hbox with ⟨_, Hborrowed⟩
  · unfold externalCtx
    itrivial
  · unfold localCtxAt
    itrivial
  ieval (simp only [typeCtx]) at Hborrowed
  icases Hborrowed with ⟨Huniq, Howner, _⟩
  have hincl : LocalLifetimeIncl (GF := GF) [] [] shorter parent := by
    intro q
    iintro _ !> _
    iapply lft_intersect_incl_l (GF := GF) G.atomicName parent extra
  imod tctx_reborrow_uniq [] [] p own parent shorter hincl tid 1 $$
    Hctx [] [] [Huniq] with ⟨_, Hnew⟩
  · unfold externalCtx
    itrivial
  · unfold localCtxAt
    itrivial
  · simp only [typeCtx]
    iframe Huniq
  ieval (simp only [typeCtx]) at Hnew
  icases Hnew with ⟨_, Hblocked, _⟩
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName extra) $$ [Hextra]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Hextra
  imod Hdeath with Hnext
  imodintro
  inext
  imod Hnext with Hd
  ihave Hd : lft_dead G.atomicName shorter $$ [Hd]
  · iapply (lft_dead_or G.atomicName parent extra).mp
    iright
    iexact Hd
  imod unblock_tctx_head tid p shorter (uniqOwnership parent own) [originalOwner] $$
    Hd [Hblocked Howner] with HctxRestored
  · simp only [typeCtx, originalOwner]
    iframe Hblocked Howner
  imodintro
  iexists parent
  iframe Hparent HctxRestored

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
