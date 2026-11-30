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

theorem write_uniq (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (size : Nat)
    (own : Ownership GF) (sized : OwnershipHasSize own size)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedWrite E L (uniqOwnership κ own) size own (uniqOwnership κ own) := by
  iunfold typedWrite
  iintro !> %v %tid %F %qL %hF #HLft #HE HL Huniq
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
    ihave Hsize : iprop(▷ ⌜vs.length = size⌝) $$ [Hown]
    · inext
      iapply sized tid vs $$ Hown
    imod Hsize with %len
    imod Hcells with Hcells
    imodintro
    iexists l, vs
    isplitl []
    · ipureintro
      exact ⟨len, rfl⟩
    iframe Hcells
    iintro HP
    imod Hclose $$ HP with ⟨Huniq, Htok⟩
    imod Hreturn $$ Htok with HL
    imodintro
    iunfold uniqOwnership
    iframe
  all_goals
    iunfold uniqOwnership at Huniq
    icases Huniq with ⟨⟩

theorem type_assign_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Value) :
    ⊢ typedInstruction E L [.hasty p.toExpr (uniqOwnership κ own), .hasty rhs.toExpr own]
      (.write .na1 p.toExpr rhs.toExpr) (fun _ => [.hasty p.toExpr (uniqOwnership κ own)]) := by
  iunfold typedInstruction
  iintro %tid #HLft #HE Htid HL HT
  have input : typeCtx tid [.hasty p.toExpr (uniqOwnership κ own), .hasty rhs.toExpr own] ⊢
      uniqOwnership κ own tid [p] ∗ own tid [rhs] := by
    simp only [typeCtx]
    iintro ⟨Hp, Hr, _⟩
    isplitl [Hp]
    · iapply (type_ctx_value tid p (uniqOwnership κ own)).mp
      isimp only [typeCtx]
      iframe
    · iapply (type_ctx_value tid rhs own).mp
      isimp only [typeCtx]
      iframe
  icases input $$ HT with ⟨Hp, Hnew⟩
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hwrite := write_uniq E L κ 1 own sized alive
  iunfold typedWrite at Hwrite
  imod Hwrite $$ %p %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE HL Hp with
    ⟨%l, %vs, %facts, Hcells, Hclose⟩
  obtain ⟨len, rfl⟩ := facts
  obtain ⟨old, rfl⟩ : ∃ old, vs = [old] := by
    cases vs with
    | nil => cases len
    | cons old tail =>
      have empty : tail.length = 0 := by simp only [List.length_cons] at len; omega
      exact ⟨old, by rw [List.length_eq_zero_iff.mp empty]⟩
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have address : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [address]
  iapply wp_fupd
  ihave Hwp := wp_write_na (GF := GF) ⊤ l old (toValue_toExpr rhs) $$ [Hcell]
  · inext
    iexact Hcell
  iapply wp_wand $$ Hwp
  iintro %_ ⟨_, Hcell⟩
  imod Hclose $$ [Hcell Hnew] with ⟨HL, Hp⟩
  · inext
    iunfold ownedCells
    iexists [rhs]
    isimp only [mapstoVec]
    iframe
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Htid HL
  have result := (type_ctx_value tid (.lit (.loc l)) (uniqOwnership κ own)).mpr
  rw [address] at result
  iapply result $$ Hp

theorem type_assign_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ : Lft) (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Value) (e : Expr)
    (closed : e.Closed []) :
    typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: T) e ⊢
      typedBody E L C (.hasty p.toExpr (uniqOwnership κ own) :: .hasty rhs.toExpr own :: T)
        (Expr.letIn .anon (.write .na1 p.toExpr rhs.toExpr) e) := by
  simp only [typedBody, typeCtx]
  iintro Hbody %tid #HLft #HE Htid HL HC ⟨Hp, Hrhs, HT⟩
  let f : Value := .recursive .anon [.anon] e closed
  let frame : ContextItem := .appR f [] []
  have fill : EvContext.fill ([frame] : Context) (.write .na1 p.toExpr rhs.toExpr) =
      Expr.letIn .anon (.write .na1 p.toExpr rhs.toExpr) e := rfl
  isimp only [← fill]
  iapply wp_bind (EvContext.fill ([frame] : Context))
  ihave Hinstr := type_assign_uniq_instr E L κ own sized alive p rhs
  iunfold typedInstruction at Hinstr
  ihave Hwp := Hinstr $$ %tid HLft HE Htid HL [Hp Hrhs]
  · isimp only [typeCtx]
    iframe
  iapply wp_wand $$ Hwp
  iintro %v ⟨Htid, HL, Hp⟩
  have resume : EvContext.fill ([frame] : Context) (↑v : Expr) = .app f.toExpr [v.toExpr] := rfl
  isimp only [resume]
  isimp only [f]
  iapply wp_rec_one .anon .anon e closed v
  inext
  have sub : unaryBody .anon .anon e v = e := rfl
  isimp only [sub]
  iunfold typeCtx at Hp
  icases Hp with ⟨Hp, _⟩
  iapply Hbody $$ %tid HLft HE Htid HL HC [$Hp $HT]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
