module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Replace.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (x : String) (arg : Expr) :
    v.toExpr.subst x arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value
  cellReplaceBody cellReplaceAfterRead cellReplaceCopies cellReplaceCleanup
  memcpyExpr deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private theorem wp_copy_then (n : Nat) (dst src : Location) (old vs : List Value)
    (dstSize : old.length = n) (srcSize : vs.length = n) (tail : Expr) (closed : tail.Closed [])
    (post : Value → IProp GF) :
    ⊢ mapstoVec dst 1 old -∗ mapstoVec src 1 vs -∗
      (mapstoVec dst 1 vs -∗ mapstoVec src 1 vs -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src))) tail)
        {{ post }} := by
  iintro Hdst Hsrc Hnext
  iapply wp_spawn_let .anon _ tail closed
  ihave Hcopy := wp_memcpy (GF := GF) ⊤ dst src old vs 1 n
    (congrArg Int.ofNat dstSize) (congrArg Int.ofNat srcSize) $$ [$Hdst $Hsrc]
  iapply wp_wand $$ Hcopy
  iintro %_ ⟨_, Hdst, Hsrc⟩
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ Hdst Hsrc

private theorem wp_delete_then (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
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

private theorem wp_new_then (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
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

private theorem wp_replace_at (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α)
    (ptr r x : Location) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      naBorrow α tid (shrCellN ptr) (ownedCells ptr ty.own tid) -∗
      boxOwnership ty.size (uninitOwnership ty.size) tid [.lit (.loc r)] -∗
      packedBox ty tid [.lit (.loc x)] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox ty tid [.lit (.loc r)] -∗
        boxOwnership ty.size (uninitOwnership ty.size) tid [.lit (.loc x)] -∗
        WP tail {{ post }}) -∗
      WP (cellReplaceCopies ty.size (.lit (.loc ptr)) (.lit (.loc x)) (.lit (.loc r)) tail)
        {{ post }} := by
  let P := ownedCells ptr ty.own tid
  iintro #HLft #HE Hpool HL #Hshr Hr Hx Hnext
  iapply fupd_wp
  have full : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  have refFull : (↑(shrCellN ptr) : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  imod alive ⊤ 1 full $$ HE HL with ⟨%q, Htok, Hctx⟩
  imod na_bor_acc α tid (shrCellN ptr) P q ⊤ ⊤ full refFull refFull $$
    HLft Hshr Htok Hpool with ⟨Hptr, Hpool, Hclose⟩
  iunfold P, ownedCells at Hptr
  iunfold packedBox at Hx
  iunfold boxOwnership at Hr Hx
  icases Hptr with ⟨%old, Hptr, Hold⟩
  icases Hr with ⟨⟨%empty, Hr, Hempty⟩, HrFree⟩
  icases Hx with ⟨⟨%replacement, Hx, Hreplacement⟩, HxFree⟩
  icases persistent_entails_right (later_mono (owned_size ty tid old)) $$ Hold with ⟨HoldSize, Hold⟩
  icases persistent_entails_right (later_mono (owned_size ty tid replacement)) $$ Hreplacement with
    ⟨HnewSize, Hreplacement⟩
  iunfold uninitOwnership at Hempty
  imod Hempty with %emptySize
  imod HoldSize with %oldSize
  imod HnewSize with %newSize
  letI := mapstoVec_timeless (GF := GF) r 1 empty
  letI := mapstoVec_timeless (GF := GF) ptr 1 old
  letI := mapstoVec_timeless (GF := GF) x 1 replacement
  imod Hr with Hr
  imod Hptr with Hptr
  imod Hx with Hx
  imodintro
  let copyIn := Expr.letIn .anon
    (memcpyExpr (.lit (.loc ptr)) (.lit (.int ty.size)) (.lit (.loc x))) tail
  have copyInClosed : copyIn.Closed [] := by simpa [copyIn] using closed
  iunfold cellReplaceCopies
  iapply wp_copy_then ty.size r ptr empty old emptySize oldSize copyIn copyInClosed post $$
    Hr Hptr [Hpool Hctx Hclose Hx Hold Hreplacement HrFree HxFree Hnext]
  iintro Hr Hptr
  iapply wp_copy_then ty.size ptr x old replacement oldSize newSize tail closed post $$
    Hptr Hx [Hpool Hctx Hclose Hr Hold Hreplacement HrFree HxFree Hnext]
  iintro Hptr Hx
  iapply fupd_wp
  imod Hclose $$ [Hptr Hreplacement] Hpool with ⟨Htok, Hpool⟩
  · inext
    iunfold P, ownedCells
    iexists replacement
    iframe Hptr Hreplacement
  imod Hctx $$ Htok with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iapply Hnext $$ Hpool HL [Hr Hold HrFree] [Hx HxFree]
  · iunfold packedBox, boxOwnership
    isplitr [HrFree]
    · inext
      iexists old
      iframe Hr Hold
    · iexact HrFree
  · iunfold boxOwnership
    isplitr [HxFree]
    · inext
      iexists replacement
      iunfold uninitOwnership
      iframe Hx
      ipureintro
      exact newSize
    · iexact HxFree

theorem wp_cell_replace_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (α : Lft) (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L α)
    (k c x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (sharedRef α (cellType ty)) tid [c] -∗ packedBox ty tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox ty tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (cellReplaceBody ty.size k.toExpr c.toExpr x.toExpr) {{ post }} := by
  iintro #HLft #HE Hpool HL Hc Hx Hret
  cases x
  case' lit literal => cases literal
  case lit.loc x =>
    cases c
    case' lit literal => cases literal
    case lit.loc c =>
      let addr := Expr.lit (.loc c)
      let src := Expr.lit (.loc x)
      let afterRead := cellReplaceAfterRead ty.size k.toExpr addr src (.var "c'")
      have closed : afterRead.Closed ["c'"] := by simp [afterRead, addr, src]
      have code : cellReplaceBody ty.size k.toExpr (Value.lit (.loc c)).toExpr
          (Value.lit (.loc x)).toExpr = .letIn (.named "c'") (.read .na1 addr) afterRead := rfl
      isimp only [code]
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
      iapply wp_spawn_let (.named "c'") _ afterRead closed
      isimp only [addr]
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
        let p := Expr.lit (.loc ptr)
        let afterAlloc := cellReplaceCopies ty.size p src (.var "r")
          (cellReplaceCleanup ty.size k.toExpr addr src (.var "r"))
        have afterAllocClosed : afterAlloc.Closed ["r"] := by
          simp [afterAlloc, p, src, addr]
        have reduce : Expr.substBinder (.named "c'") (Value.lit (.loc ptr)).toExpr afterRead =
            .letIn (.named "r") (newExpr ty.size) afterAlloc := by
          simp [afterRead, afterAlloc, addr, src, p]
          rfl
        isimp only [reduce]
        iapply wp_new_then E L tid ty.size afterAlloc afterAllocClosed post $$
          HLft HE Hpool HL [Href Hx Hcell Hfree Hret]
        iintro %r Hpool HL Hr
        cases r
        case' lit literal => cases literal
        case lit.loc r =>
          let res := Expr.lit (.loc r)
          let cleanup := cellReplaceCleanup ty.size k.toExpr addr src res
          have cleanupClosed : cleanup.Closed [] := by simp [cleanup, addr, src, res]
          have allocated : afterAlloc.subst "r" (Value.lit (.loc r)).toExpr =
              cellReplaceCopies ty.size p src res cleanup := by
            simp [afterAlloc, cleanup, addr, src, res, p]
            rfl
          isimp only [allocated, p, src, res]
          iapply wp_replace_at E L tid α ty alive ptr r x cleanup cleanupClosed post $$
            HLft HE Hpool HL Href Hr Hx [Hcell Hfree Hret]
          iintro Hpool HL Hresult Hspent
          let rVal : Value := .lit (.loc r)
          let cVal : Value := .lit (.loc c)
          let xVal : Value := .lit (.loc x)
          let jump := Expr.app k.toExpr [rVal.toExpr]
          let delX := Expr.letIn .anon (deleteExpr ty.size xVal.toExpr) jump
          have jumpClosed : jump.Closed [] := by simp [jump]
          have delXClosed : delX.Closed [] := by simp [delX, jump]
          have code : cleanup = .letIn .anon (deleteExpr 1 cVal.toExpr) delX := rfl
          isimp only [code]
          iapply wp_delete_then E L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1)
            cVal delX delXClosed post $$ HLft HE Hpool HL [Hfree Hcell] [Hspent Hresult Hret]
          · iunfold cVal, boxOwnership
            isplitr [Hfree]
            · inext
              iexists [.lit (.loc ptr)]
              isimp only [mapstoVec, uninitOwnership]
              iframe Hcell
              itrivial
            · iapply later_intro $$ Hfree
          · iintro Hpool HL
            iunfold delX
            iapply wp_delete_then E L tid ty.size (uninitOwnership ty.size)
              (uninit_ownership_has_size ty.size) xVal jump jumpClosed post $$
                HLft HE Hpool HL Hspent [Hresult Hret]
            iintro Hpool HL
            iapply Hret $$ %rVal Hpool HL Hresult
        all_goals
          iunfold boxOwnership at Hr
          icases Hr with ⟨⟩
      all_goals
        iunfold shrOwnership at Href
        icases Href with ⟨⟩
    all_goals
      iunfold packedBox, boxOwnership at Hc
      icases Hc with ⟨⟩
  all_goals
    iunfold packedBox, boxOwnership at Hx
    icases Hx with ⟨⟩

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

private theorem replace_alive (ty : PackedType GF) (wf : TyWf ty) (α κ : Lft) :
    LocalLifetimeAlive (GF := GF) ((cellReplaceParams ty wf α).external κ) [(κ, [])] α := by
  let E := (cellReplaceParams ty wf α).external κ
  have mem : (κ, α) ∈ E := by
    simp [E, cellReplaceParams, sharedRefWf, ty_outlives_E]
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

private theorem replace_body_subst (n : Nat) (k c x : Value) :
    (cellReplaceBody n (.var "return") (.var "c") (.var "x")).substValues
      [.anon, .named "return", .named "c", .named "x"] [cellReplace n, k, c, x] =
        some (cellReplaceBody n k.toExpr c.toExpr x.toExpr) := by
  simp [Expr.substValues, Expr.substList]

theorem cell_replace_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal (cellReplace ty.size) (cellReplaceType ty wf).own := by
  let fp := cellReplaceParams ty wf
  let params : Vector Binder 2 := #v[.named "c", .named "x"]
  let body := cellReplaceBody ty.size (.var "return") (.var "c") (.var "x")
  have closed : body.Closed (Binder.names (.anon :: .named "return" :: params.toList)) :=
    (cellReplace ty.size).closed
  have checked (α κ : Lft) (k : Value) (args : Vector Value 2) :
      ⊢ typedBody ((fp α).external κ) [(κ, [])] [returnCont κ k (packedBox (fp α).result)]
        (functionInputs (fp α) args) (functionBody .anon (.named "return") params body closed k args) := by
    let c := args[0]
    let x := args[1]
    have pair : args = #v[c, x] := by
      apply Vector.ext
      intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> rfl
    have values : args.toList = [c, x] := congrArg Vector.toList pair
    let ref := sharedRef α (cellType ty)
    let cEntry := TypeCtxEntry.hasty c.toExpr (packedBox ref)
    let xEntry := TypeCtxEntry.hasty x.toExpr (packedBox ty)
    have inputs : functionInputs (fp α) args = [cEntry, xEntry] := by
      unfold functionInputs
      rw [values]
      rfl
    have reduced : functionBody .anon (.named "return") params body closed k args =
        cellReplaceBody ty.size k.toExpr c.toExpr x.toExpr := by
      unfold functionBody
      rw [values]
      exact congrArg (fun e : Option Expr => e.getD body) (replace_body_subst ty.size k c x)
    let E := (fp α).external κ
    let ret := returnCont κ k (packedBox ty)
    rw [reduced, inputs]
    change ⊢ typedBody E [(κ, [])] [ret] [cEntry, xEntry]
      (cellReplaceBody ty.size k.toExpr c.toExpr x.toExpr)
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL HC Hargs
    have split : typeCtx tid [cEntry, xEntry] ⊢ typeCtx tid [cEntry] ∗ typeCtx tid [xEntry] :=
      (type_ctx_append tid [cEntry] [xEntry]).mp
    icases split $$ Hargs with ⟨Hc, Hx⟩
    ihave Hc := (type_ctx_value tid c (packedBox ref)).mp $$ Hc
    ihave Hx := (type_ctx_value tid x (packedBox ty)).mp $$ Hx
    iapply wp_cell_replace_body E [(κ, [])] tid α ty (replace_alive ty wf α κ)
      k c x (fun _ => iprop(True)) $$ HLft HE Hpool HL Hc Hx [HC]
    iintro %r Hpool HL Hbox
    have jump : ⊢ typedBody E [(κ, [])] [ret] [.hasty r.toExpr (packedBox ty)]
        (.app k.toExpr [r.toExpr]) :=
      typed_body_jump E [ret] ret (Vector.singleton r) List.mem_cons_self
    ihave Hjump := jump
    iunfold typedBody at Hjump
    iapply Hjump $$ %tid HLft HE Hpool HL HC [Hbox]
    iapply (type_ctx_value tid r (packedBox ty)).mpr $$ Hbox
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  let f := cellReplace ty.size
  iapply wp_value (show Language.IntoVal f.toExpr f from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid f (cellReplaceType ty wf).own).mpr
  have own : (cellReplaceType ty wf).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params body closed checked tid
  change ⊢ functionOwnership fp tid [f] at typed
  iapply typed

theorem wp_cell_replace_integer_pair (α : Lft) (tid : NaInvPoolName) (c ptr x : Location)
    (k : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      ▷ mapstoVec ptr 1 [.lit (.int 17), .lit (.int (-9))] -∗
      ▷ mapstoVec c 1 [.lit (.loc ptr)] -∗ ▷ freeable c 1 1 -∗
      ▷ mapstoVec x 1 [.lit (.int (-3)), .lit (.int 42)] -∗ ▷ freeable x 1 2 -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox cellIntegerPair tid [r] -∗
        (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells ptr (cellIntegerPair (GF := GF)).own tid) -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (cellReplace 2).toExpr [k.toExpr, .lit (.loc c), .lit (.loc x)]) {{ post }} := by
  let ty := cellIntegerPair (GF := GF)
  let P := ownedCells ptr ty.own tid
  let cBox : Value := .lit (.loc c)
  let xBox : Value := .lit (.loc x)
  iintro #HLft Hpool HL Hold Href Hcf Hnew Hxf Hret
  iapply fupd_wp
  have hE : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod bor_create G.atomicName G.intersectionName α P ⊤ hE $$ Hctx [Hold] with ⟨Hbor, Hdead⟩
  · inext
    iunfold P, ownedCells
    iexists [.lit (.int 17), .lit (.int (-9))]
    iframe Hold
    have own : ty.own tid [.lit (.int 17), .lit (.int (-9))] =
        cellIntegerPairOwnership tid [.lit (.int 17), .lit (.int (-9))] := rfl
    isimp only [own, cellIntegerPairOwnership]
    ipureintro
    exact ⟨17, -9, rfl⟩
  imod bor_na α tid (shrCellN ptr) P ⊤ hE $$ Hbor with #Hshared
  imodintro
  let body := cellReplaceBody 2 (.var "return") (.var "c") (.var "x")
  let args := [k, cBox, xBox]
  have closed : body.Closed (Binder.names [.anon, .named "return", .named "c", .named "x"]) :=
    (cellReplace 2).closed
  have subst : body.substValues [.anon, .named "return", .named "c", .named "x"]
      (.recursive .anon [.named "return", .named "c", .named "x"] body closed :: args) =
      some (cellReplaceBody 2 k.toExpr cBox.toExpr xBox.toExpr) :=
    replace_body_subst 2 k cBox xBox
  have beta := wp_rec_values (GF := GF) .anon [.named "return", .named "c", .named "x"]
    body closed args subst post
  have enter : (▷ WP (cellReplaceBody ty.size k.toExpr cBox.toExpr xBox.toExpr) {{ post }}) ⊢
      WP (Expr.app (cellReplace 2).toExpr [k.toExpr, .lit (.loc c), .lit (.loc x)]) {{ post }} := beta
  iapply enter
  inext
  have alive : LocalLifetimeAlive (GF := GF) [] [(α, [])] α :=
    lctx_lft_alive_local [] _ α [] (by simp) (by simp)
  iapply wp_cell_replace_body [] [(α, [])] tid α ty alive k cBox xBox post $$
    HLft [] Hpool HL [Href Hcf] [Hnew Hxf] [Hret Hdead]
  · iunfold externalCtx
    itrivial
  · have shape : packedBox (sharedRef α (cellType ty)) tid [cBox] =
        boxOwnership 1 (sharedRef α (cellType ty)).own tid [.lit (.loc c)] := rfl
    isimp only [shape, boxOwnership]
    isplitr [Hcf]
    · inext
      iexists [.lit (.loc ptr)]
      iframe Href
      have share : (sharedRef α (cellType ty)).own tid [.lit (.loc ptr)] =
          naBorrow α tid (shrCellN ptr) P := rfl
      isimp only [share]
      iexact Hshared
    · iapply later_intro $$ Hcf
  · have shape : packedBox ty tid [xBox] = boxOwnership 2 ty.own tid [.lit (.loc x)] := rfl
    isimp only [shape, boxOwnership]
    isplitr [Hxf]
    · inext
      iexists [.lit (.int (-3)), .lit (.int 42)]
      iframe Hnew
      have own : ty.own tid [.lit (.int (-3)), .lit (.int 42)] =
          cellIntegerPairOwnership tid [.lit (.int (-3)), .lit (.int 42)] := rfl
      isimp only [own, cellIntegerPairOwnership]
      ipureintro
      exact ⟨-3, 42, rfl⟩
    · iapply later_intro $$ Hxf
  · iintro %r Hpool HL Hresult
    iapply Hret $$ %r Hpool HL Hresult Hdead

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
