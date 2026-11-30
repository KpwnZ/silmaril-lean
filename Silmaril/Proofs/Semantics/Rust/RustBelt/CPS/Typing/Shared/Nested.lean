module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fracture.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow (LocalLifetimeIncl)
open Iris Iris.Std Iris.BI Iris.ProgramLogic Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem lifetime_after_sharing_mask {F : CoPset}
    (hF : (↑shrN ∪ ↑lftN : CoPset) ⊆ F) : (↑lftN : CoPset) ⊆ F \ ↑shrN := by
  have disjoint : (↑lftN : CoPset) ## ↑lrustN :=
    ndot_ne_disjoint nroot (show "lft" ≠ "lrust" by decide)
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨hF p (LawfulSet.mem_union.mpr (Or.inr hp)), ?_⟩
  intro hs
  exact disjoint p ⟨hp, nclose_subseteq lrustN "shr" p hs⟩

theorem delay_sharing_nested (ty : PointeeSharing GF) (κ κ' target : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (_hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ lft_incl G.atomicName target (lft_intersect κ κ') -∗
      bor G.atomicName G.intersectionName κ' (bor G.atomicName G.intersectionName κ
        (ownedCells l ty.own tid)) ={E}=∗ delayedSharing ty target tid l := by
  let P := bor G.atomicName G.intersectionName κ (ownedCells l ty.own tid)
  letI := ty.shared_persistent target tid l
  iintro #HLft #Hincl Hbor
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  icases (bor_unfold_idx G.atomicName G.intersectionName κ' P).mp $$ Hbor with
    ⟨%backing, %i, #Hdesc, Hi⟩
  imod inv_alloc shrN E
    (iprop(indexed_borrow_own G.intersectionName backing i 1 .stored ∨ ty.shared target tid l)) $$
    [Hi] with #Hinv
  · inext
    ileft
    iexact Hi
  imodintro
  unfold delayedSharing
  iintro !> %F %q %hF Htok
  have hShr : (↑shrN : CoPset) ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left hF
  have hLft := lifetime_after_sharing_mask hF
  imod inv_acc hShr $$ Hinv with ⟨Hstate, Hclose⟩
  icases Hstate with (>Hi | #Hshr)
  · ihave Hbor := (bor_unfold_idx G.atomicName G.intersectionName κ' P).mpr $$ [Hi]
    · iexists backing, i
      iframe Hdesc Hi
    imod bor_unnest G.atomicName G.intersectionName κ κ' (ownedCells l ty.own tid)
      (F \ ↑shrN) hLft $$ Hctx Hbor with Hnext
    imodintro
    inext
    imod Hnext with Hbor
    ihave Hbor := bor_shorten G.atomicName G.intersectionName target (lft_intersect κ κ')
      (ownedCells l ty.own tid) $$ Hincl Hbor
    imod ty.share target tid l q (F \ ↑shrN) hLft $$ HLft Hbor Htok with ⟨#Hshr, Htok⟩
    imod Hclose $$ [] with _
    · inext
      iright
      iexact Hshr
    imodintro
    iframe Hshr Htok
  · imodintro
    inext
    imod Hclose $$ [] with _
    · inext
      iright
      iexact Hshr
    imodintro
    iframe Hshr Htok

private theorem invalid_unique_vector (κ : Lft) (own : Ownership GF) (tid : NaInvPoolName)
    (vs : List Value) (bad : ¬ ∃ l : Location, vs = [.lit (.loc l)]) :
    uniqOwnership κ own tid vs = iprop(False) := by
  unfold uniqOwnership
  split
  · exact (bad ⟨_, rfl⟩).elim
  · rfl

theorem share_uniq (ty : PointeeSharing GF) (κ outer : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName outer (ownedCells l (uniqOwnership κ ty.own) tid) -∗
      lft_tok G.atomicName q outer ={E}=∗ uniqShared κ outer ty tid l ∗ lft_tok G.atomicName q outer := by
  iintro #HLft Hbor Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  have payload :
      ownedCells l (uniqOwnership κ ty.own) tid =
        iprop(∃ vs, mapstoVec l 1 vs ∗ uniqOwnership κ ty.own tid vs) := rfl
  isimp only [payload] at Hbor
  imod bor_exists G.atomicName G.intersectionName outer
    (fun vs => iprop(mapstoVec l 1 vs ∗ uniqOwnership κ ty.own tid vs)) E hE $$ Hctx Hbor with
    ⟨%vs, Hbor⟩
  imod bor_sep G.atomicName G.intersectionName outer (mapstoVec l 1 vs)
    (uniqOwnership κ ty.own tid vs) E hE $$ Hctx Hbor with ⟨Hcells, Hnested⟩
  by_cases good : ∃ inner : Location, vs = [.lit (.loc inner)]
  · obtain ⟨inner, rfl⟩ := good
    have innerOwn :
        uniqOwnership κ ty.own tid [.lit (.loc inner)] =
          bor G.atomicName G.intersectionName κ (ownedCells inner ty.own tid) := rfl
    isimp only [innerOwn] at Hnested
    imod bor_fracture outer (fun r => mapstoVec l r [.lit (.loc inner)]) E hE $$ HLft Hcells with Hcells
    imod delay_sharing_nested ty κ outer (lft_intersect κ outer) tid inner E hE $$
      HLft [] Hnested with Hdelayed
    · inext
      iapply lft_incl_refl (GF := GF) G.atomicName (lft_intersect κ outer)
    imodintro
    iframe Htok
    unfold uniqShared
    iexists inner
    iframe Hcells Hdelayed
  · isimp only [invalid_unique_vector κ ty.own tid vs good] at Hnested
    imod bor_persistent_tok G.atomicName G.intersectionName outer iprop(False) q E hE $$
      Hctx Hnested Htok with ⟨Hbad, _⟩
    imod Hbad with ⟨⟩

theorem type_deref_shr_uniq_instr (ty : PointeeSharing GF) (E : ExternalCtx) (L : LocalCtx)
    (κ κ' : Lft) (p : Expr) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (incl : LocalLifetimeIncl (GF := GF) E L κ κ') :
    ⊢ typedInstruction E L [.hasty p (shrOwnership (uniqShared κ' κ ty))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (shrOwnership (ty.shared κ))]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  have bindRead (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢
        WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iapply bindRead
  iapply Typing.wp_hasty ⊤ tid p (shrOwnership (uniqShared κ' κ ty)) _ $$ Hp
  iintro %pv %eval Hp
  clear eval
  cases pv
  case' lit lit => cases lit
  case lit.loc l =>
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    have keepLocal := (and_intro (P := localCtxAt (GF := GF) 1 L) .rfl (incl 1)).trans
      persistent_and_sep_mp
    icases keepLocal $$ HL with ⟨HL, #Hderive⟩
    ihave #Hincl := Hderive $$ HE
    have hLft : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    have hFull : (↑shrN ∪ ↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    imod alive ⊤ 1 hLft $$ HE HL with ⟨%q, Htok, Hreturn⟩
    have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
    rw [Qp.half_add_half] at halves
    icases halves.mp $$ Htok with ⟨HtokCell, HtokShare⟩
    isimp only [shrOwnership] at Hp
    iunfold uniqShared at Hp
    icases Hp with ⟨%inner, Hfrac, Hdelayed⟩
    let value : Value := .lit (.loc inner)
    letI : Fractional (fun r => mapstoVec (GF := GF) l r [value]) := mapstoVec_fractional l [value]
    imod frac_bor_acc κ (fun r => mapstoVec l r [value]) q.half ⊤ hLft $$
      HLft Hfrac HtokCell with ⟨%r, Hcell, HcloseCell⟩
    ihave #Hboth := lft_incl_glb G.atomicName κ κ' κ $$ Hincl []
    · iapply lft_incl_refl (GF := GF) G.atomicName κ
    let combined := lft_intersect κ' κ
    imod lft_incl_acc G.atomicName κ combined q.half ⊤ hLft $$ Hboth HtokShare with
      ⟨%qShare, HtokShare, HcloseShare⟩
    let reduced : CoPset := ⊤ \ ↑shrN
    iunfold delayedSharing at Hdelayed
    ihave Hstep := Hdelayed $$ %(⊤ : CoPset) %qShare %hFull HtokShare
    ihave Hcell' : ▷ mapsto l r value $$ [Hcell]
    · inext
      isimp only [mapstoVec] at Hcell
      icases Hcell with ⟨Hcell, _⟩
      iexact Hcell
    imodintro
    have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
    isimp only [locExpr]
    iapply wp_fupd
    ihave Hwp := wp_read_na (GF := GF) reduced l r value $$ Hcell'
    have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
    have step := wp_frame_step_l (s := .NotStuck) (E₁ := ⊤) (E₂ := reduced)
      (R := iprop(ty.shared combined tid inner ∗ lft_tok G.atomicName qShare combined))
      (Φ := fun w => iprop(⌜w = value⌝ ∗ mapsto l r value)) notVal CoPset.subseteq_top
    ihave Hread := step $$ [$Hstep $Hwp]
    iapply wp_wand $$ Hread
    iintro %v ⟨⟨Hshared, HtokShare⟩, %eq, Hcell⟩
    subst v
    imod HcloseShare $$ HtokShare with HtokShare
    imod HcloseCell $$ [Hcell] with HtokCell
    · iapply later_intro
      isimp only [mapstoVec]
      iframe Hcell
    ihave Htok := halves.mpr $$ [$HtokCell $HtokShare]
    imod Hreturn $$ Htok with HL
    imodintro
    isimp only [local_ctx_at_one L] at HL
    iframe Hpool HL
    have result := (type_ctx_value (GF := GF) tid value (shrOwnership (ty.shared κ))).mpr
    simp only [typeCtx] at result
    iapply result
    isimp only [value, shrOwnership]
    iapply ty.shorten combined κ tid inner $$ Hboth Hshared
  all_goals
    iunfold shrOwnership at Hp
    icases Hp with ⟨⟩

theorem type_deref_shr_uniq (ty : PointeeSharing GF) (E : ExternalCtx) (L : LocalCtx)
    (C : ContCtx GF) (T rest : TypeCtx GF) (κ κ' : Lft) (p : Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (incl : LocalLifetimeIncl (GF := GF) E L κ κ')
    (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrOwnership (uniqShared κ' κ ty)) T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr (shrOwnership (ty.shared κ)) :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Typing.type_let E L C T rest [.hasty p (shrOwnership (uniqShared κ' κ ty))]
    (fun v => [.hasty v.toExpr (shrOwnership (ty.shared κ))]) x (.read .na1 p) e closed
    (type_deref_shr_uniq_instr ty E L κ κ' p alive incl) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared
