module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Accessors
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.BorrowCreation
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Inclusion
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.OrderedDeath
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Unnest

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors}
  [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

attribute [local instance] recursive_lifetime_ctx_persistent lft_incl_persistent indexed_borrow_own_timeless

omit [ElemG GF (constOF (Auth AtomicMap))] [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))] in
private theorem raw_bor_iff (γ : GName) (κ : Lft) (P Q : IProp GF) :
    ⊢ ▷ □ (P ↔ Q) -∗ raw_bor γ κ P -∗ raw_bor γ κ Q := by
  unfold raw_bor
  iintro #Heq ⟨%i, Hi, %R, #Hrepr, #Hs⟩
  iexists i
  iframe Hi
  iexists R
  iframe Hs
  inext
  icases intuitionistically_elim $$ Hrepr with ⟨#HRP, #HPR⟩
  icases intuitionistically_elim $$ Heq with ⟨#HPQ, #HQP⟩
  imodintro
  isplit
  · iintro HR
    iapply HPQ
    iapply HRP $$ HR
  · iintro HQ
    iapply HPR
    iapply HQP $$ HQ

theorem raw_bor_shorten (γa γ : GName) (κ κ' : Lft) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) (hsub : κ ⊆ κ') :
    ⊢ recursive_lifetime_ctx γa γ -∗ raw_bor γ κ P ={E}=∗ raw_bor γ κ' P := by
  iintro #Hctx Hraw
  classical
  by_cases h : κ = κ'
  · subst κ'
    imodintro
    iexact Hraw
  · iunfold raw_bor at Hraw
    icases Hraw with ⟨%i, Hi, %Pstored, #Heq, #Hs⟩
    imod raw_bor_create γa γ κ' (indexed_borrow_own γ κ i 1 .stored) E hE $$ Hctx [Hi] with
      ⟨Hraw, _⟩
    · inext
      iexact Hi
    imod raw_idx_bor_unnest γa γ κ κ' i Pstored E hE ⟨hsub, h⟩ $$ Hctx Hs Hraw with Hraw
    imodintro
    iapply raw_bor_iff γ κ' Pstored P $$ Heq Hraw

private theorem strict_intersect_left (κ κ' : Lft) (h : κ' ≠ static) :
    lft_strict κ (lft_intersect κ κ') := by
  refine ⟨disjUnion_subset_left, ?_⟩
  intro heq
  have hs := congrArg FiniteMultiSet.size heq
  change FiniteMultiSet.size κ = FiniteMultiSet.size (κ ⊎ κ') at hs
  rw [FiniteMultiSet.size_disjUnion] at hs
  exact h (FiniteMultiSet.size_eq_zero_iff.mp (by omega))

omit [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] in
theorem idx_bor_persistent (γa : GName) (κ backing : Lft) (i : SliceName) (P : IProp GF) :
    Persistent (idx_bor γa κ backing i P) := by
  unfold idx_bor
  infer_instance

attribute [local instance] idx_bor_persistent

omit [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] in
theorem bor_unfold_idx (γa γ : GName) (κ : Lft) (P : IProp GF) :
    bor γa γ κ P ⊣⊢ ∃ (backing : Lft) (i : SliceName),
      idx_bor γa κ backing i P ∗ indexed_borrow_own γ backing i 1 .stored := by
  unfold bor raw_bor idx_bor
  constructor
  · iintro ⟨%backing, #Hincl, %i, Hi, Hdesc⟩
    iexists backing, i
    iframe Hincl Hi Hdesc
  · iintro ⟨%backing, %i, ⟨#Hincl, Hdesc⟩, Hi⟩
    iexists backing
    iframe Hincl
    iexists i
    iframe Hdesc Hi

theorem idx_bor_unnest (γa γ : GName) (κ κ' backing : Lft) (i : SliceName) (P : IProp GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ idx_bor γa κ backing i P -∗
      bor γa γ κ' (indexed_borrow_own γ backing i 1 .stored) ={E}=∗
      bor γa γ (lft_intersect κ κ') P := by
  classical
  iintro #Hctx #Hdesc Houter
  iunfold bor at Houter
  icases Houter with ⟨%outer, #HouterIncl, Hraw⟩
  by_cases hstatic : outer = static
  · subst outer
    let index := indexed_borrow_own (GF := GF) γ backing i 1 .stored
    ihave Hstatic : bor γa γ static index $$ [Hraw]
    · unfold bor
      iexists static
      iframe Hraw
      iapply lft_incl_refl (GF := GF) γa static
    imod bor_acc γa γ static index 1 E hE $$ Hctx Hstatic [] with ⟨Hi, _⟩
    · iapply lft_tok_static (GF := GF) γa 1
    imod Hi with Hi
    imodintro
    iapply bor_shorten γa γ (lft_intersect κ κ') κ P $$ [] [Hi]
    · iapply lft_intersect_incl_l (GF := GF) γa κ κ'
    · iapply (bor_unfold_idx γa γ κ P).mpr
      iexists backing, i
      iframe Hdesc Hi
  · iunfold idx_bor at Hdesc
    icases Hdesc with ⟨#HinnerIncl, %Pstored, #Heq, #Hs⟩
    let target := lft_intersect backing outer
    have hright : outer ⊆ target := by
      change outer ⊆ backing ⊎ outer
      rw [disjUnion_comm]
      exact disjUnion_subset_left
    imod raw_bor_shorten γa γ outer target (indexed_borrow_own γ backing i 1 .stored)
      E hE hright $$ Hctx Hraw with Hraw
    imod raw_idx_bor_unnest γa γ backing target i Pstored E hE
      (strict_intersect_left backing outer hstatic) $$ Hctx Hs Hraw with Hraw
    imodintro
    unfold bor
    iexists target
    isplitr [Hraw]
    · iapply lft_intersect_mono γa κ backing κ' outer $$ HinnerIncl HouterIncl
    · iapply raw_bor_iff γ target Pstored P $$ Heq Hraw

theorem rebor (γa γ : GName) (κ κ' : Lft) (P : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ lft_incl γa κ' κ -∗ bor γa γ κ P ={E}=∗
      bor γa γ κ' P ∗ (lft_dead γa κ' ={E}=∗ bor γa γ κ P) := by
  iintro #Hctx #Hincl Hbor
  icases (bor_unfold_idx γa γ κ P).mp $$ Hbor with ⟨%backing, %i, #Hdesc, Hi⟩
  imod bor_create γa γ κ' (indexed_borrow_own γ backing i 1 .stored) E hE $$ Hctx [Hi] with
    ⟨Houter, Hreturn⟩
  · inext
    iexact Hi
  imod idx_bor_unnest γa γ κ κ' backing i P E hE $$ Hctx Hdesc Houter with Hshort
  imodintro
  isplitl [Hshort]
  · iapply bor_shorten γa γ κ' (lft_intersect κ κ') P $$ [] Hshort
    iapply lft_incl_glb γa κ' κ κ' $$ Hincl []
    iapply lft_incl_refl (GF := GF) γa κ'
  · iintro Hd
    imod Hreturn $$ Hd with Hi
    imod Hi with Hi
    imodintro
    iapply (bor_unfold_idx γa γ κ P).mpr
    iexists backing, i
    iframe Hdesc Hi

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
