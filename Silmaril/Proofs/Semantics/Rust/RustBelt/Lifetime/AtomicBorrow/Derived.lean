module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.BI

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

theorem bor_acc_atomic_cons (γa γ : GName) (κ : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E,E \ ↑lftN}=∗
      (▷ P ∗ (∀ Q : IProp GF, ▷ (▷ Q ={∅}=∗ ▷ P) -∗
        ▷ Q ={E \ ↑lftN,E}=∗ bor γa γ κ Q)) ∨
      (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> True) := by
  iintro Hctx Hbor
  imod bor_acc_atomic_strong γa γ κ P E hE $$ Hctx Hbor with
    (⟨%backing, #Hincl, HP, Hclose⟩ | ⟨Hd, Hclose⟩)
  · imodintro
    ileft
    iframe HP
    iintro %Q Hreplace HQ
    imod Hclose $$ %Q [Hreplace] HQ with Hbor
    · inext
      iintro HQ _
      iapply Hreplace $$ HQ
    imodintro
    iapply bor_shorten γa γ κ backing Q $$ Hincl Hbor
  · imodintro
    iright
    iframe Hd Hclose

theorem bor_acc_atomic (γa γ : GName) (κ : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E,E \ ↑lftN}=∗
      (▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ bor γa γ κ P)) ∨
      (lft_dead γa κ ∗ |={E \ ↑lftN,E}=> True) := by
  iintro Hctx Hbor
  imod bor_acc_atomic_cons γa γ κ P E hE $$ Hctx Hbor with (⟨HP, Hclose⟩ | ⟨Hd, Hclose⟩)
  · imodintro
    ileft
    iframe HP
    iintro HP
    iapply Hclose $$ %P [] HP
    inext
    iintro HP
    imodintro
    iexact HP
  · imodintro
    iright
    iframe Hd Hclose

theorem bor_later (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ iprop(▷ P) ={E}[E \ ↑lftN]▷=∗
      bor γa γ κ P := by
  iintro #Hctx Hbor
  imod bor_acc_atomic_cons γa γ κ iprop(▷ P) E hE $$ Hctx Hbor with
    (⟨HP, Hclose⟩ | ⟨Hd, Hclose⟩)
  · imodintro
    inext
    iapply Hclose $$ %P [] HP
    inext
    iintro HP
    imodintro
    iapply later_intro $$ HP
  · imodintro
    inext
    imod Hclose with _
    iapply bor_fake γa γ κ P E hE $$ Hctx Hd

theorem bor_persistent (γa γ : GName) (κ : Lft) (P : IProp GF) [Persistent P]
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ κ P ={E}=∗ ▷ P ∨ lft_dead γa κ := by
  iintro Hctx Hbor
  imod bor_acc_atomic γa γ κ P E hE $$ Hctx Hbor with (⟨#HP, Hclose⟩ | ⟨Hd, Hclose⟩)
  · imod Hclose $$ HP with _
    imodintro
    ileft
    iexact HP
  · imod Hclose with _
    imodintro
    iright
    iexact Hd

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow
