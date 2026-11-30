module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private instance local_lifetime_fractional (κ : Lft) (parents : List Lft) :
    Fractional (fun q => localLifetimeAt (GF := GF) q κ parents) where
  fractional q r := by
    simp only [localLifetimeAt]
    constructor
    · iintro ⟨%fresh, %eq, Htok, #Hend⟩
      icases (Fractional.fractional (Φ := fun p => lft_tok (GF := GF) G.atomicName p fresh) q r).mp $$ Htok with
        ⟨Hq, Hr⟩
      isplitr [Hr]
      · iexists fresh
        isplitl []
        · ipureintro
          exact eq
        iframe Hq
        iintro !>
        iexact Hend
      · iexists fresh
        isplitl []
        · ipureintro
          exact eq
        iframe Hr
        iintro !>
        iexact Hend
    · iintro ⟨⟨%fresh, %eq, Hq, #Hend⟩, ⟨%other, %eq', Hr, _⟩⟩
      have same : fresh = other := by
        apply LawfulMultiSet.ext
        intro a
        have h := congrArg (MultiSet.multiplicity a) (eq.symm.trans eq')
        simp only [lft_intersect, multiplicity_disjUnion] at h
        omega
      subst other
      iexists fresh
      isplitl []
      · ipureintro
        exact eq
      isplitr []
      · icombine Hq Hr as Htok
        iexact Htok
      iintro !>
      iexact Hend

private instance local_ctx_fractional (L : LocalCtx) :
    Fractional (fun q => localCtxAt (GF := GF) q L) := by
  induction L with
  | nil => exact inferInstanceAs (Fractional (fun _ => iprop(True)))
  | cons a L ih =>
    obtain ⟨κ, parents⟩ := a
    exact inferInstanceAs (Fractional (fun q => iprop(localLifetimeAt q κ parents ∗ localCtxAt q L)))

theorem local_ctx_half (q : Qp) (L : LocalCtx) :
    localCtxAt (GF := GF) q L ⊣⊢ localCtxAt q.half L ∗ localCtxAt q.half L := by
  have split := (local_ctx_fractional (GF := GF) L).fractional q.half q.half
  rwa [Qp.half_add_half] at split

private theorem local_ctx_extract (q : Qp) (L : LocalCtx) {κ : Lft} {parents : List Lft}
    (mem : (κ, parents) ∈ L) :
    localCtxAt (GF := GF) q L ⊢ localLifetimeAt q κ parents ∗
      (localLifetimeAt q κ parents -∗ localCtxAt q L) := by
  induction L with
  | nil => cases mem
  | cons a L ih =>
    obtain ⟨κ', parents'⟩ := a
    rcases List.mem_cons.mp mem with h | h
    · cases h
      simp only [localCtxAt]
      iintro ⟨Hx, HL⟩
      iframe Hx
      iintro Hx
      iframe
    · simp only [localCtxAt]
      iintro ⟨Hx, HL⟩
      icases ih h $$ HL with ⟨Hentry, Hput⟩
      iframe Hentry
      iintro Hentry
      iframe Hx
      iapply Hput $$ Hentry

private theorem lft_intersect_list_elem_of_incl (parents : List Lft) (parent : Lft)
    (mem : parent ∈ parents) :
    ⊢ lft_incl (GF := GF) G.atomicName (parents.foldr lft_intersect static) parent := by
  induction parents with
  | nil => cases mem
  | cons first tail ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lft_intersect_incl_l G.atomicName parent (tail.foldr lft_intersect static)
    · iapply lft_incl_trans G.atomicName _ (tail.foldr lft_intersect static) parent
      · iapply lft_intersect_incl_r G.atomicName first (tail.foldr lft_intersect static)
      · exact ih mem

theorem lctx_lft_incl_local (E : ExternalCtx) (L : LocalCtx) (κ parent : Lft) (parents : List Lft)
    (entry : (κ, parents) ∈ L) (mem : parent ∈ parents) :
    Borrow.LocalLifetimeIncl (GF := GF) E L κ parent := by
  intro q
  iintro HL
  icases local_ctx_extract q L entry $$ HL with ⟨Hentry, _⟩
  iunfold localLifetimeAt at Hentry
  icases Hentry with ⟨%fresh, %shape, _, _⟩
  subst κ
  iintro !> _
  iapply lft_incl_trans G.atomicName _ (parents.foldr lft_intersect static) parent
  · iapply lft_intersect_incl_l G.atomicName (parents.foldr lft_intersect static) fresh
  · iapply lft_intersect_list_elem_of_incl (GF := GF) parents parent mem

private theorem common_fraction (q r : Qp) :
    ∃ p q' r' : Qp, p + q' = q ∧ p + r' = r := by
  have smaller (s : Qp) : s.half < s := by
    have := s.2
    grind
  have below {s t : Qp} (h : s.val ≤ t.val) : s.half < t := by
    have := Qp.lt_iff.mp (smaller s)
    apply Qp.lt_iff.mpr
    grind
  by_cases h : q.val ≤ r.val
  · obtain ⟨r', hr⟩ := Qp.lt_iff_exists_add.mp (below h)
    exact ⟨q.half, q.half, r', Qp.half_add_half q, hr⟩
  · have hr : r.val ≤ q.val := by grind
    obtain ⟨q', hq⟩ := Qp.lt_iff_exists_add.mp (below hr)
    exact ⟨r.half, q', r.half, hq, Qp.half_add_half r⟩

-- Each recovery wand needs its original fraction, so keep the remainders
-- while lending the common part as one intersection token.
private theorem intersect_loans (F : CoPset) (κ κ' : Lft) (q r : Qp) (P Q : IProp GF) :
    lft_tok G.atomicName q κ ∗ (lft_tok G.atomicName q κ ={F}=∗ P) ∗
      lft_tok G.atomicName r κ' ∗ (lft_tok G.atomicName r κ' ={F}=∗ Q) ⊢
    ∃ p : Qp, lft_tok G.atomicName p (lft_intersect κ κ') ∗
      (lft_tok G.atomicName p (lft_intersect κ κ') ={F}=∗ P ∗ Q) := by
  obtain ⟨p, q', r', hq, hr⟩ := common_fraction q r
  rw [← hq, ← hr]
  have splitκ := Fractional.fractional (Φ := fun f => lft_tok (GF := GF) G.atomicName f κ) p q'
  have splitκ' := Fractional.fractional (Φ := fun f => lft_tok (GF := GF) G.atomicName f κ') p r'
  iintro ⟨Hκ, Hclose, Hκ', Hclose'⟩
  icases splitκ.mp $$ Hκ with ⟨Hκ, Hq⟩
  icases splitκ'.mp $$ Hκ' with ⟨Hκ', Hr⟩
  iexists p
  isplitl [Hκ Hκ']
  · iapply (lft_tok_sep G.atomicName p κ κ').mp
    iframe
  · iintro Htok
    icases (lft_tok_sep G.atomicName p κ κ').mpr $$ Htok with ⟨Hκ, Hκ'⟩
    ihave Htok := splitκ.mpr $$ [$Hκ $Hq]
    ihave Htok' := splitκ'.mpr $$ [$Hκ' $Hr]
    imod Hclose $$ Htok with HP
    imod Hclose' $$ Htok' with HQ
    imodintro
    iframe

private theorem alive_parents (E : ExternalCtx) (L : LocalCtx) (parents : List Lft)
    (alive : ∀ parent ∈ parents, LocalLifetimeAlive (GF := GF) E L parent) :
    LocalLifetimeAlive (GF := GF) E L (parents.foldr lft_intersect static) := by
  induction parents with
  | nil =>
    intro F q hF
    iintro _ HL
    imodintro
    iexists 1
    isplitr [HL]
    · isimp only [List.foldr_nil]
      iapply lft_tok_static
    · iintro _
      imodintro
      iexact HL
  | cons κ parents ih =>
    have head := alive κ List.mem_cons_self
    have tail := ih (fun parent h => alive parent (List.mem_cons_of_mem κ h))
    intro F q hF
    iintro #HE HL
    have split := local_ctx_half (GF := GF) q L
    icases split.mp $$ HL with ⟨HL1, HL2⟩
    imod head F q.half hF $$ HE HL1 with ⟨%q1, Hκ, Hclose1⟩
    imod tail F q.half hF $$ HE HL2 with ⟨%q2, Hparents, Hclose2⟩
    imodintro
    icases intersect_loans F κ (parents.foldr lft_intersect static) q1 q2
      (localCtxAt q.half L) (localCtxAt q.half L) $$ [$Hκ $Hclose1 $Hparents $Hclose2] with
      ⟨%p, Htok, Hclose⟩
    isimp only [List.foldr_cons]
    iexists p
    iframe Htok
    iintro Htok
    imod Hclose $$ Htok with ⟨HL1, HL2⟩
    imodintro
    iapply split.mpr
    iframe

theorem lctx_lft_alive_local (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (parents : List Lft)
    (mem : (κ, parents) ∈ L) (alive : ∀ parent ∈ parents, LocalLifetimeAlive (GF := GF) E L parent) :
    LocalLifetimeAlive (GF := GF) E L κ := by
  intro F q hF
  iintro #HE HL
  -- Reserve one half for the fresh entry even when a parent also uses that entry.
  have split := local_ctx_half (GF := GF) q L
  icases split.mp $$ HL with ⟨HL1, HL2⟩
  imod alive_parents E L parents alive F q.half hF $$ HE HL1 with ⟨%q', Hparents, Hclose1⟩
  icases local_ctx_extract q.half L mem $$ HL2 with ⟨Hentry, Hput⟩
  iunfold localLifetimeAt at Hentry
  icases Hentry with ⟨%fresh, %eq, Hfresh, #Hend⟩
  subst κ
  ihave Hclose2 : iprop(lft_tok G.atomicName q.half fresh ={F}=∗ localCtxAt q.half L) $$ [Hput]
  · iintro Htok
    imodintro
    iapply Hput
    iunfold localLifetimeAt
    iexists fresh
    isplitl []
    · ipureintro
      rfl
    iframe Htok
    iintro !>
    iexact Hend
  imodintro
  icases intersect_loans F (parents.foldr lft_intersect static) fresh q' q.half
    (localCtxAt q.half L) (localCtxAt q.half L) $$ [$Hparents $Hclose1 $Hfresh $Hclose2] with
    ⟨%p, Htok, Hclose⟩
  iexists p
  iframe Htok
  iintro Htok
  imod Hclose $$ Htok with ⟨HL1, HL2⟩
  imodintro
  iapply split.mpr
  iframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
