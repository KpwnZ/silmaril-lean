module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyLayout
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)
private theorem shrLocsE_shrN (l : Location) (n : Nat) : shrLocsE l n ⊆ ↑shrN := by
  induction n generalizing l with
  | zero => exact LawfulSet.empty_subset
  | succ n ih =>
    intro i hi
    rw [shrLocsE, LawfulSet.mem_union] at hi
    rcases hi with hi | hi
    · exact nclose_subseteq shrN _ i hi
    · exact ih (l.shift 1) i hi

theorem read_shr_copy (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (layout : FracturedCopyLayout GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (shrCopyOwnership κ layout.own) layout.own (shrCopyOwnership κ layout.own) := by
  iunfold typedRead
  iintro !> %v %tid %F %qL %hF #HLft #HE Hpool HL Href
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    have hLft : ↑lftN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left hF
    have hRust : ↑lrustN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_right hF
    have hShr : ↑shrN ⊆ F := nclose_subseteq' "shr" hRust
    have hAccess : ↑lftN ∪ ↑shrN ⊆ F := fun i hi =>
      (LawfulSet.mem_union.mp hi).elim (hLft i) (hShr i)
    have hPool : shrLocsE l (layout.size + 1) ⊆ F :=
      LawfulSet.subset_trans (shrLocsE_shrN l (layout.size + 1)) hShr
    imod alive F qL hLft $$ HE HL with ⟨%q, Htok, Hrecover⟩
    iunfold shrCopyOwnership at Href
    letI := fracturedShared_persistent layout κ tid l
    ihave #Href := Href
    imod copy_layout_shr_acc layout κ tid l q F F hAccess hPool $$ HLft Href Hpool Htok with
      ⟨%r, Hpool, Hloan, Hclose⟩
    iunfold copyCellsAt at Hloan
    icases Hloan with ⟨%vs, Hcells, Hown⟩
    letI := layout.own_copy tid vs
    ihave #Hown := Hown
    imod Hcells with Hcells
    imodintro
    iexists l, vs, r
    iframe Hcells Hown
    isplitl []
    · ipureintro
      rfl
    iintro Hcells
    imod Hclose $$ Hpool [Hcells] with ⟨Hpool, Htok⟩
    · inext
      iunfold copyCellsAt
      iexists vs
      iframe Hcells Hown
    imod Hrecover $$ Htok with HL
    imodintro
    iunfold shrCopyOwnership
    iframe Hpool HL Href
  all_goals
    iunfold shrCopyOwnership at Href
    icases Href with ⟨⟩

theorem type_deref_shr_copy_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (single : layout.size = 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (shrCopyOwnership κ layout.own)]
      (.read .na1 p) (fun v => [.hasty p (shrCopyOwnership κ layout.own), .hasty v.toExpr layout.own]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  have bind (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢ WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iapply bind
  iapply Typing.wp_hasty ⊤ tid p (shrCopyOwnership κ layout.own) _ $$ Hp
  iintro %pv %eval Hp
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hread := read_shr_copy E L κ layout alive
  iunfold typedRead at Hread
  imod Hread $$ %pv %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE Hpool HL Hp with
    ⟨%l, %vs, %q, %address, Hcells, Hown, Hclose⟩
  subst pv
  letI := layout.own_copy tid vs
  ihave #Hown := Hown
  ihave Hsize : iprop(▷ ⌜vs.length = layout.size⌝) $$ []
  · inext
    iapply layout.own_size tid vs $$ Hown
  imod Hsize with %len
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp (len.trans single)
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [locExpr]
  iapply wp_fupd
  ihave Hwp := wp_read_na (GF := GF) ⊤ l q old $$ [Hcell]
  · iapply later_intro $$ Hcell
  -- The load takes a step before the delayed ownership is used.
  have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
    (R := layout.own tid [old]) (Φ := fun w => iprop(⌜w = old⌝ ∗ mapsto l q old))
    notVal LawfulSet.subset_refl
  ihave Haged := age $$ [$Hown $Hwp]
  iapply wp_wand $$ Haged
  iintro %v ⟨Hresult, %eq, Hcell⟩
  subst v
  imod Hclose $$ [Hcell] with ⟨Hpool, HL, Hp⟩
  · isimp only [mapstoVec]
    iframe
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [Hp]
  · iapply (Typing.tctx_hasty_val' tid p (.lit (.loc l)) (shrCopyOwnership κ layout.own) eval).mpr $$ Hp
  · have result := (type_ctx_value (GF := GF) tid old layout.own).mpr
    simp only [typeCtx] at result
    iapply result $$ Hresult

theorem type_deref_shr_copy_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (layout : FracturedCopyLayout GF)
    (single : layout.size = 1) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrCopyOwnership κ layout.own) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (shrCopyOwnership κ layout.own) ::
        .hasty v.toExpr layout.own :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Typing.type_let E L C T rest [.hasty p (shrCopyOwnership κ layout.own)]
    (fun v => [.hasty p (shrCopyOwnership κ layout.own), .hasty v.toExpr layout.own]) x (.read .na1 p) e
    closed (type_deref_shr_copy_path_instr E L κ layout single alive p) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
