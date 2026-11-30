module

import Silmaril.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Thms

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- Open and close an atomic borrow at the lifetime namespace. The token is
framed around the accessor and used afterwards to end the lifetime. -/
theorem atomic_lifetime_namespace_recover (P : IProp GF) :
    ⊢ ▷ P ={↑lftN}[∅]▷=∗ ▷ P := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create γa γ κ P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hbor, Hreturn⟩
  icases (bor_unfold_idx γa γ κ P).mp $$ Hbor with ⟨%backing, %i, #Hdesc, Hidx⟩
  imod inv_alloc lftN (↑lftN) (iprop(∃ r : Qp, indexed_borrow_own γ backing i r .stored)) $$
    [Hidx] with #Hinv
  · inext
    iexists 1
    iexact Hidx
  ihave #Hat : at_bor γa γ κ lftN P $$ []
  · unfold at_bor
    iexists backing, i
    iframe Hdesc
    iright
    iframe Hinv
    ipureintro
    rfl
  imod at_bor_acc_lftN γa γ κ P _ LawfulSet.subset_refl $$ Hctx Hat with
    (⟨HP, Hclose⟩ | ⟨Hd, _⟩)
  · imod Hclose $$ HP with _
    imod Hend $$ Htok with Hnext
    imodintro
    inext
    imod Hnext with Hd
    iapply Hreturn $$ Hd
  · iexfalso
    iapply lft_tok_dead γa 1 κ $$ Htok Hd

/-- End the backing lifetime and open its atomic borrow in a disjoint
namespace, with a public lifetime that also contains a second atom. -/
theorem atomic_disjoint_namespace_after_death (P : IProp GF) (N : Namespace)
    (disjoint : (↑N : CoPset) ## ↑lftN) :
    ⊢ ▷ P ={↑N ∪ ↑lftN}[∅]▷=∗
      ∃ γa γ κ, at_bor γa γ κ N P ∗ lft_dead γa κ ∗ ▷ P := by
  let E : CoPset := ↑N ∪ ↑lftN
  have hE : (↑lftN : CoPset) ⊆ E := LawfulSet.union_subset_right
  have hN : (↑N : CoPset) ⊆ E := LawfulSet.union_subset_left
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) E with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ E hE $$ Hctx with ⟨%a, Htok, #Hend⟩
  imod recursive_lifetime_create γa γ E hE $$ Hctx with ⟨%b, _, _⟩
  let original : Lft := {a}
  let other : Lft := {b}
  let κ := lft_intersect original other
  imod bor_create γa γ original P E hE $$ Hctx HP with ⟨Hbor, Hreturn⟩
  ihave Hbor := bor_shorten γa γ κ original P $$ [] Hbor
  · iapply lft_intersect_incl_l (GF := GF) γa original other
  icases (bor_unfold_idx γa γ κ P).mp $$ Hbor with ⟨%backing, %i, #Hdesc, Hidx⟩
  imod inv_alloc N E (indexed_borrow_own γ backing i 1 .stored) $$ [Hidx] with #Hinv
  · inext
    iexact Hidx
  ihave #Hat : at_bor γa γ κ N P $$ []
  · unfold at_bor
    iexists backing, i
    iframe Hdesc
    ileft
    iframe Hinv %disjoint
  ihave Hdeath : (|={E}[∅]▷=> lft_dead γa original) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl hE
    iapply Hend $$ Htok
  imod Hdeath with Hnext
  imodintro
  inext
  imod Hnext with #Hd
  imod Hreturn $$ Hd with Hrecovered
  imod at_bor_acc γa γ κ N P E hE hN $$ Hctx Hat with (⟨HP, Hclose⟩ | ⟨HdPublic, Hclose⟩)
  · imod Hclose $$ HP with _
    imodintro
    iexists γa, γ, κ
    iframe Hat Hrecovered
    iapply (lft_dead_or γa original other).mp
    ileft
    iexact Hd
  · imod Hclose with _
    imodintro
    iexists γa, γ, κ
    iframe Hat HdPublic Hrecovered

/-- Replace the first slice with a stronger payload, read it and its neighbor,
then recover each original payload through its creation receipt. -/
theorem atomic_replace_and_recover (P Q R : IProp GF) :
    ⊢ ▷ P -∗ ▷ Q -∗ ▷ R ={↑lftN}[∅]▷=∗ ▷ P ∗ ▷ R := by
  iintro HP HQ HR
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create γa γ κ P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hbor, HreturnP⟩
  imod bor_create γa γ κ R _ LawfulSet.subset_refl $$ Hctx HR with ⟨Hneighbor, HreturnR⟩
  imod bor_acc_atomic_cons γa γ κ P _ LawfulSet.subset_refl $$ Hctx Hbor with
    (⟨HP, Hreplace⟩ | ⟨Hd, _⟩)
  · ihave HPQ := later_sep.mpr $$ [$HP $HQ]
    imod Hreplace $$ %iprop(P ∗ Q) [] HPQ with Hbor
    · inext
      iintro HPQ
      icases later_sep.mp $$ HPQ with ⟨HP, _⟩
      imodintro
      iexact HP
    imod bor_acc_atomic γa γ κ iprop(P ∗ Q) _ LawfulSet.subset_refl $$ Hctx Hbor with
      (⟨HPQ, Hclose⟩ | ⟨Hd, _⟩)
    · imod Hclose $$ HPQ with _
      imod bor_acc γa γ κ R 1 _ LawfulSet.subset_refl $$ Hctx Hneighbor Htok with ⟨HR, HcloseR⟩
      imod HcloseR $$ HR with ⟨_, Htok⟩
      imod Hend $$ Htok with Hnext
      imodintro
      inext
      imod Hnext with #Hd
      imod HreturnP $$ Hd with HP
      imod HreturnR $$ Hd with HR
      imodintro
      iframe HP HR
    · iexfalso
      iapply lft_tok_dead γa 1 κ $$ Htok Hd
  · iexfalso
    iapply lft_tok_dead γa 1 κ $$ Htok Hd

end Silmaril.Semantics.Rust.RustBelt.Lifetime
