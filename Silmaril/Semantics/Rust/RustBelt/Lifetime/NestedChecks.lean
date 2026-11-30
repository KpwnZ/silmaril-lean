module

import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- Unnest a live outer borrow at a backing key distinct from the inner one.
Shortening the outer borrow makes the public intersection repeat the inner atom. -/
theorem nested_distinct_backings (P : IProp GF) : ⊢ ▷ P ={↑lftN}[↑lftN]▷=∗ ▷ P := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Ha, _⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%b, Hb, _⟩
  let inner : Lft := {a}
  let outer : Lft := {b}
  let shortened := lft_intersect outer inner
  imod bor_create γa γ inner P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hinner, _⟩
  imod bor_create γa γ outer (bor γa γ inner P) _ LawfulSet.subset_refl $$ Hctx [Hinner] with
    ⟨Houter, _⟩
  · inext
    iexact Hinner
  ihave Houter := bor_shorten γa γ shortened outer (bor γa γ inner P) $$ [] Houter
  · iapply lft_intersect_incl_l (GF := GF) γa outer inner
  imod bor_unnest γa γ inner shortened P _ LawfulSet.subset_refl $$ Hctx Houter with Hnext
  imodintro
  inext
  imod Hnext with Hflat
  let half := (1 : Qp).half
  have ha := (lft_tok_fractional (GF := GF) γa inner).fractional half half
  have hb := (lft_tok_fractional (GF := GF) γa outer).fractional half half
  rw [Qp.half_add_half] at ha hb
  icases ha.mp $$ Ha with ⟨Ha₁, Ha₂⟩
  icases hb.mp $$ Hb with ⟨Hb, _⟩
  ihave HouterTok := (lft_tok_sep (GF := GF) γa half outer inner).mp $$ [$Hb $Ha₂]
  ihave Htok := (lft_tok_sep (GF := GF) γa half inner shortened).mp $$ [$Ha₁ $HouterTok]
  imod bor_acc γa γ (lft_intersect inner shortened) P half _ LawfulSet.subset_refl $$
    Hctx Hflat Htok with ⟨HP, _⟩
  imodintro
  iexact HP

/-- The outer backing is static, so the indexed case opens it with the static token. -/
theorem nested_static (P : IProp GF) : ⊢ ▷ P ={↑lftN}[↑lftN]▷=∗ ▷ P := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod bor_create γa γ static P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hinner, _⟩
  imod bor_create γa γ static (bor γa γ static P) _ LawfulSet.subset_refl $$ Hctx [Hinner] with
    ⟨Houter, _⟩
  · inext
    iexact Hinner
  imod bor_unnest γa γ static static P _ LawfulSet.subset_refl $$ Hctx Houter with Hnext
  imodintro
  inext
  imod Hnext with Hflat
  imod bor_acc γa γ (lft_intersect static static) P 1 _ LawfulSet.subset_refl $$
    Hctx Hflat [] with ⟨HP, _⟩
  · have heq : lft_intersect static static = static := by
      simp only [lft_intersect, static, disjUnion_empty_right]
    rw [heq]
    iapply lft_tok_static (GF := GF) γa 1
  imodintro
  iexact HP

/-- End the outer lifetime before unnesting. The result is a borrow at the
dead public intersection, even with distinct inner and outer backings. -/
theorem nested_dead (P : IProp GF) :
    ⊢ ▷ P ={↑lftN}[∅]▷=∗ |={↑lftN}[↑lftN]▷=>
      ∃ γa γ κ, lft_dead γa κ ∗ bor γa γ κ P := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let outer : Lft := {a}
  imod bor_create γa γ static P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hinner, _⟩
  imod bor_create γa γ outer (bor γa γ static P) _ LawfulSet.subset_refl $$ Hctx [Hinner] with
    ⟨Houter, _⟩
  · inext
    iexact Hinner
  imod Hend $$ Htok with Hnext
  imodintro
  inext
  imod Hnext with #Hd
  iapply step_fupd_wand $$ [Houter] [Hd]
  · iapply bor_unnest γa γ static outer P _ LawfulSet.subset_refl $$ Hctx Houter
  · iintro Hflat
    iexists γa, γ, (lft_intersect static outer)
    iframe Hflat
    iapply (lft_dead_or γa static outer).mp
    iright
    iexact Hd

end Silmaril.Semantics.Rust.RustBelt.Lifetime
