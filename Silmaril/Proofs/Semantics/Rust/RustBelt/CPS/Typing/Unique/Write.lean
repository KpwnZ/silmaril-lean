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

theorem type_assign_uniq_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs : Expr) :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ own), .hasty rhs own]
      (.write .na1 p rhs) (fun _ => [.hasty p (uniqOwnership κ own)]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, Hr, _⟩
  iapply wp_bind_item (.writeL .na1 rhs) (e := p) (whole := .write .na1 p rhs) rfl
  iapply Typing.wp_hasty ⊤ tid p (uniqOwnership κ own) _ $$ Hp
  iintro %pv %eval Hp
  isimp only [ContextItem.fill]
  iapply wp_bind_item (.writeR .na1 pv) (e := rhs) (whole := .write .na1 pv.toExpr rhs) rfl
  iapply Typing.wp_hasty ⊤ tid rhs own _ $$ Hr
  iintro %value _ Hnew
  isimp only [ContextItem.fill]
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hwrite := write_uniq E L κ 1 own sized alive
  iunfold typedWrite at Hwrite
  imod Hwrite $$ %pv %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE HL Hp with
    ⟨%l, %vs, %facts, Hcells, Hclose⟩
  obtain ⟨len, rfl⟩ := facts
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have address : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [address]
  iapply wp_fupd
  ihave Hwp := wp_write_na (GF := GF) ⊤ l old (toValue_toExpr value) $$ [Hcell]
  · inext
    iexact Hcell
  iapply wp_wand $$ Hwp
  iintro %_ ⟨_, Hcell⟩
  imod Hclose $$ [Hcell Hnew] with ⟨HL, Hp⟩
  · inext
    iunfold ownedCells
    iexists [value]
    isimp only [mapstoVec]
    iframe
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [Hp]
  · iapply (Typing.tctx_hasty_val' tid p (.lit (.loc l)) (uniqOwnership κ own) eval).mpr $$ Hp
  · itrivial

theorem type_assign_uniq_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (own : Ownership GF) (sized : OwnershipHasSize own 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p rhs e : Expr) (closed : e.Closed [])
    (extract : TypeCtxExtractCtx E L [.hasty p (uniqOwnership κ own), .hasty rhs own] T rest) :
    typedBody E L C (.hasty p (uniqOwnership κ own) :: rest) e ⊢
      typedBody E L C T (Expr.letIn .anon (.write .na1 p rhs) e) :=
  Typing.type_seq E L C T rest [.hasty p (uniqOwnership κ own), .hasty rhs own]
    [.hasty p (uniqOwnership κ own)] (.write .na1 p rhs) e closed
    (type_assign_uniq_path_instr E L κ own sized alive p rhs) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
