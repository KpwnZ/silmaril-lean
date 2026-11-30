module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem invalid_unique_vector (κ : Lft) (own : Ownership GF) (tid : NaInvPoolName)
    (vs : List Value) (bad : ¬ ∃ l : Location, vs = [.lit (.loc l)]) :
    uniqOwnership κ own tid vs = iprop(False) := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    cases v with
    | recursive => rfl
    | lit lit =>
      cases lit <;> try rfl
      cases rest with
      | cons => rfl
      | nil => exact (bad ⟨_, rfl⟩).elim

theorem type_deref_uniq_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ κ' : Lft)
    (p : Expr) (own : Ownership GF) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (incl : LocalLifetimeIncl (GF := GF) E L κ κ') :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ (uniqOwnership κ' own))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (uniqOwnership κ own)]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  have bindRead (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢
        WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iapply bindRead
  iapply Typing.wp_hasty ⊤ tid p (uniqOwnership κ (uniqOwnership κ' own)) _ $$ Hp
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
    have hTop : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    imod alive ⊤ 1 hTop $$ HE HL with ⟨%q, Htok, Hreturn⟩
    iunfold lftCtx at HLft
    have outerOwn :
        uniqOwnership κ (uniqOwnership κ' own) tid [.lit (.loc l)] =
          bor G.atomicName G.intersectionName κ
            iprop(∃ vs, mapstoVec l 1 vs ∗ uniqOwnership κ' own tid vs) := rfl
    isimp only [outerOwn] at Hp
    imod bor_exists G.atomicName G.intersectionName κ
      (fun vs => iprop(mapstoVec l 1 vs ∗ uniqOwnership κ' own tid vs)) ⊤ hTop $$ HLft Hp with
      ⟨%vs, Hbor⟩
    imod bor_sep G.atomicName G.intersectionName κ (mapstoVec l 1 vs)
      (uniqOwnership κ' own tid vs) ⊤ hTop $$ HLft Hbor with ⟨Hcells, Hnested⟩
    by_cases good : ∃ inner : Location, vs = [.lit (.loc inner)]
    · obtain ⟨inner, rfl⟩ := good
      let value : Value := .lit (.loc inner)
      have innerOwn :
          uniqOwnership κ' own tid [.lit (.loc inner)] =
            bor G.atomicName G.intersectionName κ' (ownedCells inner own tid) := rfl
      isimp only [innerOwn] at Hnested
      imod bor_acc G.atomicName G.intersectionName κ (mapstoVec l 1 [value]) q ⊤ hTop $$
        HLft Hcells Htok with ⟨Hcells, Hclose⟩
      ihave Hcell : ▷ mapsto l 1 value $$ [Hcells]
      · inext
        isimp only [mapstoVec] at Hcells
        icases Hcells with ⟨Hcell, _⟩
        iexact Hcell
      ihave Hflat := bor_unnest G.atomicName G.intersectionName κ' κ (ownedCells inner own tid)
        ⊤ hTop $$ HLft Hnested
      imodintro
      have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
      isimp only [locExpr]
      iapply wp_fupd
      ihave Hwp := wp_read_na (GF := GF) ⊤ l 1 value $$ Hcell
      have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
      have step := wp_frame_step_l (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
        (R := bor G.atomicName G.intersectionName (lft_intersect κ' κ) (ownedCells inner own tid))
        (Φ := fun w => iprop(⌜w = value⌝ ∗ mapsto l 1 value)) notVal LawfulSet.subset_refl
      ihave Hread := step $$ [$Hflat $Hwp]
      iapply wp_wand $$ Hread
      iintro %v ⟨Hflat, %eq, Hcell⟩
      subst v
      imod Hclose $$ [Hcell] with ⟨_, Htok⟩
      · iapply later_intro
        isimp only [mapstoVec]
        iframe Hcell
      imod Hreturn $$ Htok with HL
      imodintro
      isimp only [local_ctx_at_one L] at HL
      iframe Hpool HL
      have result := (type_ctx_value (GF := GF) tid value (uniqOwnership κ own)).mpr
      simp only [typeCtx] at result
      iapply result
      isimp only [value, uniqOwnership]
      iapply bor_shorten G.atomicName G.intersectionName κ (lft_intersect κ' κ)
        (ownedCells inner own tid) $$ [] Hflat
      iapply lft_incl_glb G.atomicName κ κ' κ $$ Hincl []
      iapply lft_incl_refl (GF := GF) G.atomicName κ
    · isimp only [invalid_unique_vector κ' own tid vs good] at Hnested
      imod bor_persistent_tok G.atomicName G.intersectionName κ iprop(False) q ⊤ hTop $$
        HLft Hnested Htok with ⟨Hbad, _⟩
      imod Hbad with ⟨⟩
  all_goals
    iunfold uniqOwnership at Hp
    icases Hp with ⟨⟩

theorem type_deref_uniq_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ κ' : Lft) (p : Expr) (own : Ownership GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (incl : LocalLifetimeIncl (GF := GF) E L κ κ')
    (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (uniqOwnership κ (uniqOwnership κ' own)) T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr (uniqOwnership κ own) :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Typing.type_let E L C T rest [.hasty p (uniqOwnership κ (uniqOwnership κ' own))]
    (fun v => [.hasty v.toExpr (uniqOwnership κ own)]) x (.read .na1 p) e closed
    (type_deref_uniq_uniq_instr E L κ κ' p own alive incl) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
