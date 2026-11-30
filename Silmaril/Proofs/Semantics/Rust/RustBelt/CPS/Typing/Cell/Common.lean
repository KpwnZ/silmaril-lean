module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem wp_copy_then (n : Nat) (dst src : Location) (q : Qp) (old vs : List Value)
    (dstSize : old.length = n) (srcSize : vs.length = n) (tail : Expr) (closed : tail.Closed [])
    (post : Value → IProp GF) :
    ⊢ mapstoVec dst 1 old -∗ mapstoVec src q vs -∗
      (mapstoVec dst 1 vs -∗ mapstoVec src q vs -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src))) tail)
        {{ post }} := by
  iintro Hdst Hsrc Hnext
  iapply wp_spawn_let .anon _ tail closed
  ihave Hcopy := wp_memcpy (GF := GF) ⊤ dst src old vs q n
    (congrArg Int.ofNat dstSize) (congrArg Int.ofNat srcSize) $$ [$Hdst $Hsrc]
  iapply wp_wand $$ Hcopy
  iintro %_ ⟨_, Hdst, Hsrc⟩
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ Hdst Hsrc

theorem wp_delete_then (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (n : Nat) (own : Ownership GF) (sized : OwnershipHasSize own n) (p : Value)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership n own tid [p] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (deleteExpr n p.toExpr) tail) {{ post }} := by
  iintro #HLft #HE Hpool HL Hbox Hnext
  iapply wp_spawn_let .anon _ tail closed
  ihave Hdelete := type_delete_instr E L n own sized p.toExpr
  iunfold typedInstruction at Hdelete
  ihave Hdelete := Hdelete $$ %tid HLft HE Hpool HL [Hbox]
  · iapply (type_ctx_value tid p (boxOwnership n own)).mpr $$ Hbox
  iapply wp_wand $$ Hdelete
  iintro %_ ⟨Hpool, HL, _⟩
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ Hpool HL

theorem wp_new_then (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (n : Nat) (tail : Expr) (closed : tail.Closed ["r"]) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        boxOwnership n (uninitOwnership n) tid [r] -∗ WP (tail.subst "r" r.toExpr) {{ post }}) -∗
      WP (Expr.letIn (.named "r") (newExpr n) tail) {{ post }} := by
  iintro #HLft #HE Hpool HL Hnext
  iapply wp_spawn_let (.named "r") _ tail closed
  ihave Hnew := type_new_instr (GF := GF) E L (n : Int) (Int.natCast_nonneg n)
  iunfold typedInstruction at Hnew
  ihave Hnew := Hnew $$ %tid HLft HE Hpool HL []
  · iunfold typeCtx
    itrivial
  iapply wp_wand $$ Hnew
  iintro %r ⟨Hpool, HL, Hbox⟩
  isimp only [Int.toNat_natCast] at Hbox
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ %r Hpool HL
  iapply (type_ctx_value tid r (boxOwnership n (uninitOwnership n))).mp $$ Hbox

private theorem external_entry (E : ExternalCtx) (α β : Lft) (h : (α, β) ∈ E) :
    externalCtx E ⊢ lft_incl (GF := GF) G.atomicName α β := by
  induction E with
  | nil => exact (List.not_mem_nil h).elim
  | cons entry rest ih =>
    obtain ⟨κ, κ'⟩ := entry
    change iprop(lifetimeIncl κ κ' ∗ externalCtx rest) ⊢ _
    iintro ⟨Hentry, Hrest⟩
    rcases List.mem_cons.mp h with he | ht
    · cases he
      have same : lifetimeIncl (GF := GF) α β = lft_incl G.atomicName α β := rfl
      isimp only [same] at Hentry
      iexact Hentry
    · iapply ih ht $$ Hrest

theorem cell_alive_of_external (E : ExternalCtx) (α κ : Lft) (mem : (κ, α) ∈ E) :
    LocalLifetimeAlive (GF := GF) E [(κ, [])] α := by
  have alive : LocalLifetimeAlive (GF := GF) E [(κ, [])] κ :=
    lctx_lft_alive_local E _ κ [] (by simp) (by simp)
  intro F qL hF
  iintro #HE HL
  ihave #Hincl := external_entry E κ α mem $$ HE
  imod alive F qL hF $$ HE HL with ⟨%q, Htok, Hclose⟩
  imod lft_incl_acc G.atomicName κ α q F hF $$ Hincl Htok with ⟨%r, Htok, Hback⟩
  imodintro
  iexists r
  iframe Htok
  iintro Htok
  imod Hback $$ Htok with Htok
  iapply Hclose $$ Htok

/-- Read the one-cell shared-reference box. Its allocation is still live
and can be deleted after the caller has used the persistent Cell view. -/
theorem wp_load_shared_cell_box_then (ty : PackedType GF) (α : Lft) (tid : NaInvPoolName)
    (c : Value) (x : String) (tail : Expr) (closed : tail.Closed [x]) (post : Value → IProp GF) :
    ⊢ packedBox (sharedRef α (cellType ty)) tid [c] -∗
      (∀ ptr : Location, naBorrow α tid (shrCellN ptr) (ownedCells ptr ty.own tid) -∗
        boxOwnership 1 (uninitOwnership 1) tid [c] -∗
        WP (tail.subst x (.lit (.loc ptr))) {{ post }}) -∗
      WP (Expr.letIn (.named x) (.read .na1 c.toExpr) tail) {{ post }} := by
  iintro Hc Hnext
  cases c
  case' lit literal => cases literal
  case lit.loc c =>
    have boxShape : packedBox (sharedRef α (cellType ty)) tid [.lit (.loc c)] =
        boxOwnership 1 (sharedRef α (cellType ty)).own tid [.lit (.loc c)] := rfl
    isimp only [boxShape] at Hc
    iunfold boxOwnership at Hc
    icases Hc with ⟨⟨%vs, Hcells, Href⟩, Hfree⟩
    iapply fupd_wp
    have sized : (sharedRef α (cellType ty)).own tid vs ⊢ ⌜vs.length = 1⌝ :=
      owned_size (sharedRef α (cellType ty)) tid vs
    icases persistent_entails_right (later_mono sized) $$ Href with ⟨Hsize, Href⟩
    imod Hsize with %len
    obtain ⟨ptr, rfl⟩ := List.length_eq_one_iff.mp len
    iunfold mapstoVec at Hcells
    icases Hcells with ⟨Hcell, _⟩
    imodintro
    iapply wp_spawn_let (.named x) _ tail closed
    isimp only [show (Value.lit (.loc c)).toExpr = Expr.lit (.loc c) from rfl]
    ihave Hread := wp_read_na (GF := GF) ⊤ c 1 ptr $$ Hcell
    iapply wp_wand $$ Hread
    iintro %w ⟨%eq, Hcell⟩
    subst w
    inext
    have ownShape : (sharedRef α (cellType ty)).own tid [ptr] =
        shrOwnership ((cellType ty).shared α) tid [ptr] := rfl
    isimp only [ownShape] at Href
    cases ptr
    case' lit literal => cases literal
    case lit.loc ptr =>
      have shrShape : shrOwnership ((cellType ty).shared α) tid [.lit (.loc ptr)] =
          naBorrow α tid (shrCellN ptr) (ownedCells ptr ty.own tid) := rfl
      isimp only [shrShape] at Href
      iunfold Expr.substBinder
      isimp only [show (Value.lit (.loc ptr)).toExpr = Expr.lit (.loc ptr) from rfl]
      iapply Hnext $$ %ptr Href [Hcell Hfree]
      iunfold boxOwnership
      isplitr [Hfree]
      · inext
        iexists [.lit (.loc ptr)]
        isimp only [mapstoVec, uninitOwnership]
        iframe Hcell
        itrivial
      · iapply later_intro $$ Hfree
    all_goals
      iunfold shrOwnership at Href
      icases Href with ⟨⟩
  all_goals
    iunfold packedBox, boxOwnership at Hc
    icases Hc with ⟨⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell
