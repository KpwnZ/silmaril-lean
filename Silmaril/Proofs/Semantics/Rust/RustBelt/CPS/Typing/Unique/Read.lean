module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Unique.LocalContext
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

theorem type_deref_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (copy : OwnershipCopy own) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Value) :
    ⊢ typedInstruction E L [.hasty p.toExpr (uniqOwnership κ own)]
      (.read .na1 p.toExpr) (fun v => [.hasty p.toExpr (uniqOwnership κ own), .hasty v.toExpr own]) := by
  iunfold typedInstruction
  iintro %tid #HLft #HE Hpool HL HT
  ihave Hp := (type_ctx_value tid p (uniqOwnership κ own)).mp $$ HT
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hread := read_uniq E L κ own copy alive
  iunfold typedRead at Hread
  imod Hread $$ %p %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE Hpool HL Hp with
    ⟨%l, %vs, %q, %address, Hcells, Hown, Hclose⟩
  subst p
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
  iunfold typeCtx
  have ref := (type_ctx_value tid (.lit (.loc l)) (uniqOwnership κ own)).mpr
  rw [locExpr, typeCtx] at ref
  ihave ⟨Hp, _⟩ := ref $$ Hp
  iframe Hp
  iapply (type_ctx_value tid old own).mpr $$ Hresult

theorem type_deref_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ : Lft) (own : Ownership GF) (copy : OwnershipCopy own)
    (sized : OwnershipHasSize own 1) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Value) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x])) :
    (∀ v : Value, typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: .hasty v.toExpr own :: T)
      (Expr.substBinder x v.toExpr e)) ⊢
    typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: T)
      (Expr.letIn x (.read .na1 p.toExpr) e) := by
  simp only [typedBody, typeCtx]
  iintro Hbody %tid #HLft #HE Hpool HL HC ⟨Hp, HT⟩
  let f : Value := .recursive .anon [x] e closed
  let frame : ContextItem := .appR f [] []
  have fill : EvContext.fill ([frame] : Context) (.read .na1 p.toExpr) =
      Expr.letIn x (.read .na1 p.toExpr) e := rfl
  isimp only [← fill]
  iapply wp_bind (EvContext.fill ([frame] : Context))
  ihave Hinstr := type_deref_uniq_instr E L κ own copy sized alive p
  iunfold typedInstruction at Hinstr
  ihave Hwp := Hinstr $$ %tid HLft HE Hpool HL [Hp]
  · isimp only [typeCtx]
    iframe
  iapply wp_wand $$ Hwp
  iintro %v ⟨Hpool, HL, Hout⟩
  have resume : EvContext.fill ([frame] : Context) (↑v : Expr) = .app f.toExpr [v.toExpr] := rfl
  isimp only [resume]
  isimp only [f]
  iapply wp_rec_one .anon x e closed v
  inext
  have sub : unaryBody .anon x e v = Expr.substBinder x v.toExpr e := rfl
  isimp only [sub]
  isimp only [typeCtx] at Hout
  icases Hout with ⟨Hp, Hv, _⟩
  iapply Hbody $$ %v %tid HLft HE Hpool HL HC [$Hp $Hv $HT]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
