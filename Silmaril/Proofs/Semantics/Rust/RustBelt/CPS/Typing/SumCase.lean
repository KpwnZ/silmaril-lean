module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

omit G in
private theorem wrong_ref (shared : NaInvPoolName → Location → IProp GF) (tid : NaInvPoolName)
    (v : Value) (invalid : ¬ ∃ l, v = .lit (.loc l)) :
    shrOwnership shared tid [v] = iprop(False) := by
  cases v with
  | recursive => rfl
  | lit lit =>
    cases lit with
    | loc l => exact (invalid ⟨l, rfl⟩).elim
    | _ => rfl

theorem type_case_shr' (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (sharedRef κ ty).own :: T) e) ∨
      (⊢ typedBody E L C (.hasty p (sharedRef κ (packedSum types)).own :: T) e)) types branches) :
    ⊢ typedBody E L C (.hasty p (sharedRef κ (packedSum types)).own :: T)
      (.case (.read .na1 p) branches) := by
  let sumRef := (sharedRef κ (packedSum types)).own
  change ⊢ typedBody E L C (.hasty p sumRef :: T) (.case (.read .na1 p) branches)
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
  iapply wp_hasty ⊤ tid p sumRef _ $$ Hpath
  iintro %v %eval Hsum
  by_cases good : ∃ l : Location, v = .lit (.loc l)
  · obtain ⟨l, rfl⟩ := good
    have shape : sumRef tid [.lit (.loc l)] = sumShared types κ tid l := rfl
    isimp only [shape] at Hsum
    ihave #Hsum := Hsum
    iunfold sumShared at Hsum
    icases Hsum with ⟨%tag, Hview⟩
    cases lookup : types[tag]? with
    | none =>
      isimp only [lookup] at Hview
      iexfalso
      iexact Hview
    | some ty =>
      obtain ⟨branch, branchLookup, typed⟩ : ∃ e, branches[tag]? = some e ∧
          ((⊢ typedBody E L C (.hasty (sumPayloadPath p) (sharedRef κ ty).own :: T) e) ∨
          (⊢ typedBody E L C (.hasty p sumRef :: T) e)) := by
        have member := checked.getElem? tag
        rw [lookup] at member
        cases found : branches[tag]? with
        | none => simp [found, Option.Forall₂] at member
        | some branch => exact ⟨branch, rfl, by simpa [found, Option.Forall₂] using member⟩
      isimp only [lookup] at Hview
      icases Hview with ⟨#Hheader, Hpayload⟩
      iapply fupd_wp
      isimp only [← local_ctx_at_one L] at HL
      have top : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
      imod alive ⊤ 1 top $$ HE HL with ⟨%q, Htok, Hrestore⟩
      imod frac_bor_acc κ (sumHeader l tag ty.size (sumPayloadSize types)) q ⊤ top $$
        HLft Hheader Htok with ⟨%r, Hloan, Hclose⟩
      isimp only [sumHeader, later_sep] at Hloan
      icases Hloan with ⟨Hcell, Hpad⟩
      imodintro
      isimp only [Value.toExpr]
      ihave Hread := wp_read_na ⊤ l r (.lit (.int tag)) $$ Hcell
      iapply wp_wand $$ Hread
      iintro %w ⟨%eq, Hcell⟩
      subst w
      isimp only [Value.toExpr]
      have nonnegative : 0 ≤ (tag : Int) := Int.natCast_nonneg _
      have index : branches[(tag : Int).toNat]? = some branch := by
        simpa using branchLookup
      iapply wp_case_literal nonnegative index
      inext
      iapply fupd_wp
      imod Hclose $$ [Hcell Hpad] with Htok
      · isimp only [sumHeader, later_sep]
        iframe Hpad
        iapply later_intro $$ Hcell
      imod Hrestore $$ Htok with HL
      isimp only [local_ctx_at_one L] at HL
      imodintro
      rcases typed with payload | whole
      · ihave Htyped := payload
        iunfold typedBody at Htyped
        iapply Htyped $$ %tid HLft HE Hpool HL HC [Hpayload HT]
        isimp only [typeCtx]
        iframe HT
        have offset : evalPath (sumPayloadPath p) = some (.lit (.loc (l.shift 1))) := by
          simp [sumPayloadPath, evalPath, eval]
        iapply (tctx_hasty_val' tid (sumPayloadPath p) (.lit (.loc (l.shift 1)))
          (sharedRef κ ty).own offset).mpr
        have view : (sharedRef κ ty).own tid [.lit (.loc (l.shift 1))] =
            ty.shared κ tid (l.shift 1) := rfl
        isimp only [view]
        iexact Hpayload
      · ihave Htyped := whole
        iunfold typedBody at Htyped
        iapply Htyped $$ %tid HLft HE Hpool HL HC [Hpayload HT]
        isimp only [typeCtx]
        iframe HT
        iapply (tctx_hasty_val' tid p (.lit (.loc l)) sumRef eval).mpr
        isimp only [shape, sumShared]
        iexists tag
        isimp only [lookup]
        iframe Hheader Hpayload
  · have invalid : sumRef tid [v] = iprop(False) :=
      wrong_ref (sumShared types κ) tid v good
    isimp only [invalid] at Hsum
    iexfalso
    iexact Hsum

theorem type_case_shr (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (mem : .hasty p (sharedRef κ (packedSum types)).own ∈ T)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      ⊢ typedBody E L C (.hasty (sumPayloadPath p) (sharedRef κ ty).own :: T) e) types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) := by
  let own := (sharedRef κ (packedSum types)).own
  have copy : OwnershipCopy own := by
    intro tid vs
    change Persistent (shrOwnership (sumShared types κ) tid vs)
    unfold shrOwnership
    split <;> infer_instance
  refine (type_case_shr' E L C T p κ types branches alive (checked.imp Or.inl)).trans ?_
  exact typed_body_tctx_incl E L C (copy_elem_of_tctx_incl E L T p own copy mem) _

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
