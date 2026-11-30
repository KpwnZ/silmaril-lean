module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem rebuild_sum (types : List (PackedType GF)) (tid : NaInvPoolName)
    (l : Location) (tag : Nat) (ty : PackedType GF) (lookup : types[tag]? = some ty) :
    sumHeader l tag ty.size (sumPayloadSize types) 1 ∗ ownedCells (l.shift 1) ty.own tid ⊢
      ownedCells l (sumOwnership types) tid := by
  iintro H
  iapply (split_sum_mt types tid l).mpr
  iexists tag
  isimp only [sumSplitPayload, lookup]
  iexact H

theorem type_case_uniq' (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (uniqOwnership κ ty.own) :: T) e) ∨
      (⊢ typedBody E L C (.hasty p (uniqOwnership κ (packedSum types).own) :: T) e)) types branches) :
    ⊢ typedBody E L C (.hasty p (uniqOwnership κ (packedSum types).own) :: T)
      (.case (.read .na1 p) branches) := by
  let sumOwn := uniqOwnership κ (packedSum types).own
  have sumOwn_eq : sumOwn = uniqOwnership κ (packedSum types).own := rfl
  rw [← sumOwn_eq] at checked ⊢
  have bindCase (post : Value → IProp GF) :
      WP (Expr.read .na1 p) {{ v, WP (Expr.case v.toExpr branches) {{ post }} }} ⊢
        WP (Expr.case (.read .na1 p) branches) {{ post }} :=
    wp_bind (EvContext.fill ([.case branches] : Context))
  have bindRead (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢
        WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iunfold typedBody
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL HC ⟨Hpath, HT⟩
  iapply bindCase
  iapply bindRead
  iapply wp_hasty ⊤ tid p sumOwn _ $$ Hpath
  iintro %v %eval Hsum
  by_cases good : ∃ l : Location, v = .lit (.loc l)
  · obtain ⟨l, rfl⟩ := good
    let P := ownedCells l (sumOwnership types) tid
    have shape : sumOwn tid [.lit (.loc l)] = bor G.atomicName G.intersectionName κ P := rfl
    isimp only [shape] at Hsum
    have top : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    imod alive ⊤ 1 top $$ HE HL with ⟨%q, Htok, Hreturn⟩
    ihave #Hctx := HLft
    iunfold lftCtx at Hctx
    imod bor_acc_cons G.atomicName G.intersectionName κ P q ⊤ top $$ Hctx Hsum Htok with
      ⟨Hcells, Hclose⟩
    ihave Hsplit := later_mono (split_sum_mt types tid l).mp $$ Hcells
    icases later_exists.mpr $$ Hsplit with ⟨%tag, Hview⟩
    cases lookup : types[tag]? with
    | none =>
      isimp only [sumSplitPayload, lookup] at Hview
      imod Hview with ⟨⟩
    | some ty =>
      obtain ⟨branch, branchLookup, typed⟩ : ∃ e, branches[tag]? = some e ∧
          ((⊢ typedBody E L C (.hasty (sumPayloadPath p) (uniqOwnership κ ty.own) :: T) e) ∨
          (⊢ typedBody E L C (.hasty p sumOwn :: T) e)) := by
        have member := checked.getElem? tag
        rw [lookup] at member
        cases found : branches[tag]? with
        | none => simp [found, Option.Forall₂] at member
        | some branch => exact ⟨branch, rfl, by simpa [found, Option.Forall₂] using member⟩
      isimp only [sumSplitPayload, lookup, sumHeader, later_sep] at Hview
      icases Hview with ⟨⟨Htag, Hpad⟩, Hpayload⟩
      imodintro
      isimp only [Value.toExpr]
      ihave Hread := wp_read_na ⊤ l 1 (.lit (.int tag)) $$ Htag
      iapply wp_wand $$ Hread
      iintro %w ⟨%eq, Htag⟩
      subst w
      isimp only [Value.toExpr]
      have index : branches[(tag : Int).toNat]? = some branch := by simpa using branchLookup
      iapply wp_case_literal (Int.natCast_nonneg _) index
      inext
      iapply fupd_wp
      rcases typed with payload | whole
      · let Q := ownedCells (l.shift 1) ty.own tid
        ihave Hrestore : iprop(▷ (▷ Q ={∅}=∗ ▷ P)) $$ [Htag Hpad]
        · inext
          iintro Hnew
          imodintro
          inext
          iapply rebuild_sum types tid l tag ty lookup
          isimp only [sumHeader]
          iframe Htag Hpad Hnew
        ihave Hnew : iprop(▷ Q) $$ [Hpayload]
        · iapply later_intro $$ Hpayload
        imod Hclose $$ %Q Hrestore Hnew with ⟨Href, Htok⟩
        imod Hreturn $$ Htok with HL
        isimp only [local_ctx_at_one L] at HL
        imodintro
        ihave Htyped := payload
        iunfold typedBody at Htyped
        iapply Htyped $$ %tid HLft HE Hpool HL HC [Href HT]
        isimp only [typeCtx]
        iframe HT
        have offset : evalPath (sumPayloadPath p) = some (.lit (.loc (l.shift 1))) := by
          simp [sumPayloadPath, evalPath, eval]
        iapply (tctx_hasty_val' tid (sumPayloadPath p) (.lit (.loc (l.shift 1)))
          (uniqOwnership κ ty.own) offset).mpr
        iunfold uniqOwnership
        iexact Href
      · ihave Hrestore : iprop(▷ (▷ P ={∅}=∗ ▷ P)) $$ []
        · iintro !> Hnew
          imodintro
          iexact Hnew
        ihave Hnew : iprop(▷ P) $$ [Htag Hpad Hpayload]
        · iapply later_intro
          iapply rebuild_sum types tid l tag ty lookup
          isimp only [sumHeader]
          iframe Htag Hpad Hpayload
        imod Hclose $$ %P Hrestore Hnew with ⟨Href, Htok⟩
        imod Hreturn $$ Htok with HL
        isimp only [local_ctx_at_one L] at HL
        imodintro
        ihave Htyped := whole
        iunfold typedBody at Htyped
        iapply Htyped $$ %tid HLft HE Hpool HL HC [Href HT]
        isimp only [typeCtx]
        iframe HT
        iapply (tctx_hasty_val' tid p (.lit (.loc l)) sumOwn eval).mpr
        isimp only [shape]
        iexact Href
  · have invalid : sumOwn tid [v] = iprop(False) := by
      cases v with
      | recursive => rfl
      | lit lit =>
        cases lit with
        | loc l => exact (good ⟨l, rfl⟩).elim
        | _ => rfl
    isimp only [invalid] at Hsum
    iexfalso
    iexact Hsum

theorem type_case_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T T' : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (take : TypeCtxExtractHasty E L p (uniqOwnership κ (packedSum types).own) T T')
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (uniqOwnership κ ty.own) :: T') e) ∨
      (⊢ typedBody E L C (.hasty p (uniqOwnership κ (packedSum types).own) :: T') e)) types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) :=
  (type_case_uniq' E L C T' p κ types branches alive checked).trans
    (typed_body_tctx_incl E L C take (.case (.read .na1 p) branches))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
