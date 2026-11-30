module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem payload_fits (types : List (PackedType GF)) (tag : Nat) (ty : PackedType GF)
    (lookup : types[tag]? = some ty) : ty.size ≤ sumPayloadSize types := by
  induction types generalizing tag with
  | nil => simp at lookup
  | cons head tail ih =>
    cases tag with
    | zero =>
      have eq : head = ty := Option.some.inj lookup
      subst head
      exact Nat.le_max_left _ _
    | succ i =>
      exact Nat.le_trans (ih i lookup) (Nat.le_max_right _ _)

private theorem part_entry (tid : NaInvPoolName) (p : Expr) (l : Location) (n size : Nat)
    (own : Ownership GF) (eval : evalPath p = some (.lit (.loc l))) :
    ownedCells l own tid ∗ freeableSize n size l ⊢
      typeCtxEntry tid (.hasty p (ownPtrOwnership n size own)) := by
  iintro ⟨Hcells, Hfree⟩
  iapply (tctx_hasty_val' tid p (.lit (.loc l)) (ownPtrOwnership n size own) eval).mpr
  isimp only [ownPtrOwnership]
  isplitl [Hcells]
  · iapply later_intro $$ Hcells
  iapply later_intro $$ Hfree

theorem type_case_own' (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (n : Nat) (types : List (PackedType GF)) (branches : List Expr)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (ownedSumParts p n types ty T) e) ∨
      (⊢ typedBody E L C (.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own) :: T) e))
      types branches) :
    ⊢ typedBody E L C (.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own) :: T)
      (.case (.read .na1 p) branches) := by
  let sumOwn := ownPtrOwnership n (1 + sumPayloadSize types) (sumOwnership types)
  change List.Forall₂ (fun ty e =>
    (⊢ typedBody E L C (ownedSumParts p n types ty T) e) ∨
    (⊢ typedBody E L C (.hasty p sumOwn :: T) e)) types branches at checked
  change ⊢ typedBody E L C (.hasty p sumOwn :: T) (.case (.read .na1 p) branches)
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
    isimp only [sumOwn, ownPtrOwnership] at Hsum
    icases Hsum with ⟨Hcells, Hfree⟩
    ihave Hsplit := later_mono (split_sum_mt types tid l).mp $$ Hcells
    icases later_exists.mpr $$ Hsplit with ⟨%tag, Hview⟩
    cases lookup : types[tag]? with
    | none =>
      isimp only [sumSplitPayload, lookup] at Hview
      iapply fupd_wp
      imod Hview with ⟨⟩
    | some ty =>
      obtain ⟨branch, branchLookup, typed⟩ : ∃ e, branches[tag]? = some e ∧
          ((⊢ typedBody E L C (ownedSumParts p n types ty T) e) ∨
          (⊢ typedBody E L C (.hasty p sumOwn :: T) e)) := by
        have member := checked.getElem? tag
        rw [lookup] at member
        cases found : branches[tag]? with
        | none => simp [found, Option.Forall₂] at member
        | some branch => exact ⟨branch, rfl, by simpa [found, Option.Forall₂] using member⟩
      isimp only [sumSplitPayload, lookup, sumHeader, later_sep] at Hview
      icases Hview with ⟨⟨Htag, Hpad⟩, Hpayload⟩
      isimp only [Value.toExpr]
      ihave Hread := wp_read_na ⊤ l 1 (.lit (.int tag)) $$ Htag
      iapply wp_wand $$ Hread
      iintro %w ⟨%eq, Htag⟩
      subst w
      isimp only [Value.toExpr]
      have index : branches[(tag : Int).toNat]? = some branch := by simpa using branchLookup
      iapply wp_case_literal (Int.natCast_nonneg _) index
      inext
      rcases typed with parts | whole
      · ihave Htyped := parts
        iunfold typedBody at Htyped
        iapply Htyped $$ %tid HLft HE Hpool HL HC [Htag Hpad Hpayload Hfree HT]
        isimp only [ownedSumParts, typeCtx]
        iframe HT
        let pad := sumPayloadSize types - ty.size
        have sizes : 1 + sumPayloadSize types = 1 + ty.size + pad := by
          have fits := payload_fits types tag ty lookup
          dsimp [pad]
          omega
        have next : (l.shift 1).shift ty.size = l.shift (1 + (ty.size : Int)) := by
          cases l
          simp [Location.shift, Int.add_assoc]
        have split := (freeable_sz_split (GF := GF) n 1 (ty.size + pad) l).mp.trans
          (sep_mono_right (freeable_sz_split n ty.size pad (l.shift 1)).mp)
        have split' : freeableSize (GF := GF) n (1 + sumPayloadSize types) l ⊢
            freeableSize n 1 l ∗ freeableSize n ty.size (l.shift 1) ∗
              freeableSize n pad (l.shift (1 + (ty.size : Int))) := by
          rw [sizes, Nat.add_assoc, ← next]
          exact split
        icases split' $$ Hfree with ⟨HfreeTag, HfreePayload, HfreePad⟩
        have atTag : evalPath (.binOp .offset p (.lit (.int 0))) = some (.lit (.loc l)) := by
          have zero : l.shift 0 = l := by cases l; simp [Location.shift]
          simp [evalPath, eval, zero]
        have atPayload : evalPath (sumPayloadPath p) = some (.lit (.loc (l.shift 1))) := by
          simp [sumPayloadPath, evalPath, eval]
        have atPad : evalPath (.binOp .offset p (.lit (.int (1 + (ty.size : Int))))) =
            some (.lit (.loc (l.shift (1 + (ty.size : Int))))) := by
          simp [evalPath, eval]
        isplitl [Htag HfreeTag]
        · iapply part_entry tid _ l n 1 (uninitOwnership 1) atTag
          iframe HfreeTag
          iunfold ownedCells
          iexists [.lit (.int tag)]
          isimp only [mapstoVec, uninitOwnership]
          iframe Htag
          ipureintro
          rfl
        isplitl [Hpayload HfreePayload]
        · iapply part_entry tid _ (l.shift 1) n ty.size ty.own atPayload
          iframe Hpayload HfreePayload
        iapply part_entry tid _ _ n pad (uninitOwnership pad) atPad
        iframe HfreePad
        icases Hpad with ⟨%padding, %length_eq, Hpad⟩
        iunfold ownedCells
        iexists padding
        iframe Hpad
        isimp only [uninitOwnership]
        ipureintro
        dsimp [pad]
        omega
      · ihave Htyped := whole
        iunfold typedBody at Htyped
        iapply Htyped $$ %tid HLft HE Hpool HL HC [Htag Hpad Hpayload Hfree HT]
        isimp only [typeCtx]
        iframe HT
        iapply (tctx_hasty_val' tid p (.lit (.loc l)) sumOwn eval).mpr
        isimp only [sumOwn, ownPtrOwnership]
        isplitr [Hfree]
        · iapply later_intro
          iapply (split_sum_mt types tid l).mpr
          iexists tag
          isimp only [sumSplitPayload, lookup, sumHeader]
          iframe Htag Hpad Hpayload
        · iapply later_intro $$ Hfree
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

theorem type_case_own (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T T' : TypeCtx GF)
    (p : Expr) (n : Nat) (types : List (PackedType GF)) (branches : List Expr)
    (take : TypeCtxExtractHasty E L p (ownPtrOwnership n (packedSum types).size (packedSum types).own) T T')
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (ownedSumParts p n types ty T') e) ∨
      (⊢ typedBody E L C (.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own) :: T') e))
      types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) :=
  (type_case_own' E L C T' p n types branches checked).trans
    (typed_body_tctx_incl E L C take (.case (.read .na1 p) branches))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
