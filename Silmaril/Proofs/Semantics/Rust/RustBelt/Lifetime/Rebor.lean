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

/-- The new slice is backed by the intersection of the old backing key and
the shorter lifetime. At static, the token opens the index borrow directly. -/
theorem rebor (γa γ : GName) (κ κ' : Lft) (P : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ lft_incl γa κ' κ -∗ bor γa γ κ P ={E}=∗
      bor γa γ κ' P ∗ (lft_dead γa κ' ={E}=∗ bor γa γ κ P) := by
  classical
  iintro #Hctx #Hincl Hbor
  iunfold bor, raw_bor at Hbor
  icases Hbor with ⟨%backing, #Hbacking, %i, Hi, %Pstored, #Heq, #Hs⟩
  let index := indexed_borrow_own (GF := GF) γ backing i 1 .stored
  imod raw_bor_create γa γ κ' index E hE $$ Hctx [Hi] with ⟨Hraw, Hinh⟩
  · inext
    iexact Hi
  ihave #Hshort := lft_incl_trans γa κ' κ backing $$ Hincl Hbacking
  ihave Hborrow : (|={E}=> bor γa γ κ' P) $$ [Hraw]
  · by_cases hstatic : κ' = static
    · subst κ'
      ihave Hstatic : bor γa γ static index $$ [Hraw]
      · unfold bor
        iexists static
        iframe Hraw
        iapply lft_incl_refl (GF := GF) γa static
      imod bor_acc γa γ static index 1 E hE $$ Hctx Hstatic [] with ⟨Hi, _⟩
      · iapply lft_tok_static (GF := GF) γa 1
      imod Hi with Hi
      imodintro
      unfold bor raw_bor
      iexists backing
      iframe Hshort
      iexists i
      iframe Hi
      iexists Pstored
      iframe Heq Hs
    · let target := lft_intersect backing κ'
      have hright : κ' ⊆ target := by
        change κ' ⊆ backing ⊎ κ'
        rw [disjUnion_comm]
        exact disjUnion_subset_left
      imod raw_bor_shorten γa γ κ' target index E hE hright $$ Hctx Hraw with Hraw
      imod raw_idx_bor_unnest γa γ backing target i Pstored E hE
        (strict_intersect_left backing κ' hstatic) $$ Hctx Hs Hraw with Hraw
      imodintro
      unfold bor
      iexists target
      isplitr [Hraw]
      · iapply lft_incl_glb (GF := GF) γa κ' backing κ' $$ Hshort []
        iapply lft_incl_refl (GF := GF) γa κ'
      · iapply raw_bor_iff γ target Pstored P $$ Heq Hraw
  imod Hborrow with Hborrow
  imodintro
  iframe Hborrow
  iintro Hd
  imod Hinh $$ Hd with Hi
  imod Hi with Hi
  imodintro
  unfold bor raw_bor
  iexists backing
  iframe Hbacking
  iexists i
  iframe Hi
  iexists Pstored
  iframe Heq Hs

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
