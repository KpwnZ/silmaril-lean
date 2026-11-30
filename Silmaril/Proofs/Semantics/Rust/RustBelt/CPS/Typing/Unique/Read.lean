module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Context
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem read_uniq (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (copy : OwnershipCopy own)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (uniqOwnership κ own) own (uniqOwnership κ own) := by
  iunfold typedRead
  iintro !> %v %tid %F %qL %hF #HLft #HE Hpool HL Huniq
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    have hLft : ↑lftN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left hF
    imod alive F qL hLft $$ HE HL with ⟨%q, Htok, Hreturn⟩
    iunfold uniqOwnership at Huniq
    iunfold lftCtx at HLft
    imod bor_acc G.atomicName G.intersectionName κ (ownedCells l own tid) q F hLft $$
      HLft Huniq Htok with ⟨HP, Hclose⟩
    iunfold ownedCells at HP
    icases HP with ⟨%vs, Hcells, Hown⟩
    letI : Persistent (own tid vs) := copy tid vs
    ihave #Hcopy := Hown
    imod Hcells with Hcells
    imodintro
    iexists l, vs, 1
    isplitl []
    · ipureintro
      rfl
    iframe Hcells
    isplitl []
    · iexact Hcopy
    iintro Hcells
    imod Hclose $$ [Hcells] with ⟨Huniq, Htok⟩
    · iunfold ownedCells
      iapply later_exists_mp (Φ := fun vs => iprop(mapstoVec l 1 vs ∗ own tid vs))
      iexists vs
      iapply later_sep.mpr
      iframe Hcopy
      iapply later_intro $$ Hcells
    imod Hreturn $$ Htok with HL
    imodintro
    iunfold uniqOwnership
    iframe
  all_goals
    iunfold uniqOwnership at Huniq
    icases Huniq with ⟨⟩

theorem type_deref_uniq_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (copy : OwnershipCopy own) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ own)]
      (.read .na1 p) (fun v => [.hasty p (uniqOwnership κ own), .hasty v.toExpr own]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  iapply wp_bind_item (.read .na1) (e := p) (whole := .read .na1 p) rfl
  iapply Typing.wp_hasty ⊤ tid p (uniqOwnership κ own) _ $$ Hp
  iintro %pv %eval Hp
  isimp only [ContextItem.fill]
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hread := read_uniq E L κ own copy alive
  iunfold typedRead at Hread
  imod Hread $$ %pv %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE Hpool HL Hp with
    ⟨%l, %vs, %q, %address, Hcells, Hown, Hclose⟩
  subst pv
  -- The size law gives a pure fact, which is timeless under the caller update.
  letI : Persistent (own tid vs) := copy tid vs
  ihave #Hown := Hown
  ihave Hsize : iprop(▷ ⌜vs.length = 1⌝) $$ []
  · inext
    iapply sized tid vs $$ Hown
  imod Hsize with %len
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [locExpr]
  iapply wp_fupd
  ihave Hwp := wp_read_na (GF := GF) ⊤ l q old $$ [Hcell]
  · iapply later_intro $$ Hcell
  have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
  -- The read takes a step before the result can use the delayed ownership.
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := ⊤) (E₂ := ⊤)
    (R := own tid [old]) (Φ := fun w => iprop(⌜w = old⌝ ∗ mapsto l q old))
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
  · iapply (Typing.tctx_hasty_val' tid p (.lit (.loc l)) (uniqOwnership κ own) eval).mpr $$ Hp
  · have result := (type_ctx_value tid old own).mpr
    simp only [typeCtx] at result
    iapply result $$ Hresult

theorem type_deref_uniq_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (own : Ownership GF) (copy : OwnershipCopy own)
    (sized : OwnershipHasSize own 1) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (uniqOwnership κ own) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (uniqOwnership κ own) :: .hasty v.toExpr own :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Typing.type_let E L C T rest [.hasty p (uniqOwnership κ own)]
    (fun v => [.hasty p (uniqOwnership κ own), .hasty v.toExpr own]) x (.read .na1 p) e
    closed (type_deref_uniq_path_instr E L κ own copy sized alive p) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
