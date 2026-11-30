module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed Cell
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

omit [ElemG GF (constOF RefCellGhost)] in
private theorem fixed_value (v : Value) (name : String) (arg : Expr) :
    v.toExpr.subst name arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value refcellAcquireSome refcellAcquireNone
  refcellAcquireSuccess refmutInitialize productOffsetPath sumMemcpyExpr sumUnitExpr
  sumPayloadPath memcpyExpr deleteExpr newExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

omit [ElemG GF (constOF RefCellGhost)] in
private theorem wp_write_paths (p rhs : Expr) (l : Location) (old v : Value)
    (dst : evalPath p = some (.lit (.loc l))) (src : evalPath rhs = some v) :
    ▷ mapsto (GF := GF) l 1 old ⊢
      WP (Expr.write .na1 p rhs) {{ _w, mapsto l 1 v }} := by
  let post : Value → IProp GF := fun _ => mapsto l 1 v
  have bindDst : WP p {{ r, WP (Expr.write .na1 r.toExpr rhs) {{ post }} }} ⊢
      WP (Expr.write .na1 p rhs) {{ post }} :=
    wp_bind (EvContext.fill ([.writeL .na1 rhs] : CPS.Context))
  let addr : Value := .lit (.loc l)
  have bindSrc : WP rhs {{ w, WP (Expr.write .na1 addr.toExpr w.toExpr) {{ post }} }} ⊢
      WP (Expr.write .na1 addr.toExpr rhs) {{ post }} :=
    wp_bind (EvContext.fill ([.writeR .na1 addr] : CPS.Context))
  iintro Hcell
  iapply bindDst
  ihave Hdst := wp_eval_path (GF := GF) ⊤ p addr dst
  iapply wp_wand $$ Hdst
  iintro %r %hr
  subst r
  iapply bindSrc
  ihave Hsrc := wp_eval_path (GF := GF) ⊤ rhs v src
  iapply wp_wand $$ Hsrc
  iintro %w %hw
  subst w
  isimp only [addr, Value.toExpr]
  have store := wp_write_na (GF := GF) ⊤ l old (toValue_toExpr v)
  ihave Hstore := store $$ Hcell
  isimp only [Value.toExpr] at Hstore
  iapply wp_wand $$ Hstore
  iintro %_ ⟨_, Hcell⟩
  iunfold post
  iexact Hcell

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refcell_guard_initialize (variant : PackedType GF) (width : variant.size = 2) (tid : NaInvPoolName)
    (base guard : Location) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ boxOwnership 2 (uninitOwnership 2) tid [.lit (.loc guard)] -∗
      variant.own tid [.lit (.loc (base.shift 1)), .lit (.loc base)] -∗
      (packedBox (variant) tid [.lit (.loc guard)] -∗ WP tail {{ post }}) -∗
      WP (refmutInitialize (.lit (.loc base)) (.lit (.loc guard)) tail) {{ post }} := by
  iintro Hbox Hloan Hnext
  iunfold boxOwnership at Hbox
  icases Hbox with ⟨⟨%vs, Hcells, Hlen⟩, Hfree⟩
  iunfold uninitOwnership at Hlen
  iapply fupd_wp
  imod Hlen with %len
  have two : ∃ a b : Value, vs = [a, b] := by
    cases vs with
    | nil => simp at len
    | cons a rest =>
      have one : rest.length = 1 := by simpa using len
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp one
      exact ⟨a, b, rfl⟩
  obtain ⟨oldValue, oldCount, rfl⟩ := two
  isimp only [mapstoVec] at Hcells
  icases Hcells with ⟨Hvalue, Hcount, _⟩
  imodintro
  let dst := Expr.lit (.loc guard)
  let bp := Expr.lit (.loc base)
  let storeCount := Expr.write .na1 (productOffsetPath dst 1) bp
  let rest := Expr.letIn .anon storeCount tail
  have restClosed : rest.Closed [] := by simpa [rest, storeCount, dst, bp] using closed
  iunfold refmutInitialize
  iapply wp_spawn_let .anon _ rest restClosed
  ihave Hwrite := wp_write_paths dst (productOffsetPath bp 1) guard oldValue
    (.lit (.loc (base.shift 1))) rfl rfl $$ Hvalue
  iapply wp_wand $$ Hwrite
  iintro %_ Hvalue
  inext
  iunfold Expr.substBinder, rest
  iapply wp_spawn_let .anon _ tail closed
  ihave Hwrite := wp_write_paths (productOffsetPath dst 1) bp (guard.shift 1) oldCount
    (.lit (.loc base)) rfl rfl $$ [Hcount]
  · iapply later_intro $$ Hcount
  iapply wp_wand $$ Hwrite
  iintro %_ Hcount
  inext
  iunfold Expr.substBinder
  iapply Hnext
  have shape : packedBox variant = boxOwnership 2 variant.own := by
    change boxOwnership variant.size variant.own = _
    rw [width]
  isimp only [shape]
  iunfold boxOwnership
  isplitr [Hfree]
  · inext
    iexists [.lit (.loc (base.shift 1)), .lit (.loc base)]
    isimp only [mapstoVec]
    iframe Hvalue Hcount Hloan
  · iapply later_intro $$ Hfree

theorem wp_refmut_initialize (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (base guard : Location) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ boxOwnership 2 (uninitOwnership 2) tid [.lit (.loc guard)] -∗
      refmutOwnership α ty tid [.lit (.loc (base.shift 1)), .lit (.loc base)] -∗
      (packedBox (refmutType α ty) tid [.lit (.loc guard)] -∗ WP tail {{ post }}) -∗
      WP (refmutInitialize (.lit (.loc base)) (.lit (.loc guard)) tail) {{ post }} :=
  wp_refcell_guard_initialize (refmutType α ty) rfl tid base guard tail closed post

omit [ElemG GF (constOF RefCellGhost)] in
theorem value_ctx_cons (tid : NaInvPoolName) (v : Value) (own : Ownership GF) (T : TypeCtx GF) :
    ⊢ own tid [v] -∗ typeCtx tid T -∗ typeCtx tid (.hasty v.toExpr own :: T) := by
  iintro Hv HT
  have split : typeCtx tid (.hasty v.toExpr own :: T) ⊣⊢
      iprop(typeCtx tid [.hasty v.toExpr own] ∗ typeCtx tid T) :=
    type_ctx_append tid [.hasty v.toExpr own] T
  iapply split.mpr
  iframe HT
  iapply (type_ctx_value tid v own).mpr $$ Hv

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refcell_guard_some (E : ExternalCtx) (L : LocalCtx) (variant : PackedType GF) (width : variant.size = 2)
    (tid : NaInvPoolName) (k r guard : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗ packedBox (variant) tid [guard] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ((packedSum [packedUnit, variant])) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireSome k.toExpr r.toExpr guard.toExpr) {{ post }} := by
  let result := (packedSum [packedUnit, variant])
  let types := [packedUnit, variant]
  let uninit3 : Ownership GF := boxOwnership 3 (uninitOwnership 3)
  let uninit2 : Ownership GF := boxOwnership 2 (uninitOwnership 2)
  let tail := Expr.letIn .anon (deleteExpr 2 guard.toExpr) (.app k.toExpr [])
  have tailClosed : tail.Closed [] := by simp [tail]
  have jumpClosed : (Expr.app k.toExpr []).Closed [] := by simp
  have sizeResult : result.size = 3 := by
    change 1 + max 0 (max variant.size 0) = 3
    rw [width]
    decide
  have write : ⊢ typedWrite E L uninit3 (packedSum types).size (packedSum types).own
      (packedBox result) :=
    by
      have sized : OwnershipHasSize result.own 3 := sizeResult ▸ owned_size result
      have shape : packedBox result = boxOwnership 3 result.own := by
        change boxOwnership result.size result.own = _
        rw [sizeResult]
      simpa only [show (packedSum types).size = 3 from sizeResult, shape] using
        (write_box E L 3 (uninitOwnership 3) result.own (uninit_ownership_has_size 3) sized)
  have read : ⊢ typedRead E L (packedBox variant) variant.own uninit2 :=
    by
      have sized : OwnershipHasSize variant.own 2 := width ▸ owned_size variant
      have shape : packedBox variant = boxOwnership 2 variant.own := by
        change boxOwnership variant.size variant.own = _
        rw [width]
      simpa only [shape] using (read_box_move E L 2 variant.own sized)
  have instr := type_sum_memcpy_instr E L 1 types variant uninit3 (packedBox result)
    (packedBox variant) uninit2 r.toExpr guard.toExpr rfl write read
  iintro #HLft #HE Hpool HL Hr Hguard Hnext
  iunfold refcellAcquireSome
  have intWidth : (variant.size : Int) = 2 := congrArg Int.ofNat width
  simp only [intWidth] at instr
  iapply wp_spawn_let .anon _ tail tailClosed
  ihave Hcopy := instr
  iunfold typedInstruction at Hcopy
  ihave Hcopy := Hcopy $$ %tid HLft HE Hpool HL [Hr Hguard]
  · iapply value_ctx_cons tid r uninit3 _ $$ Hr
    iapply (type_ctx_value tid guard (packedBox variant)).mpr $$ Hguard
  iapply wp_wand $$ Hcopy
  iintro %_ ⟨Hpool, HL, HT⟩
  inext
  iunfold Expr.substBinder, tail
  have split : typeCtx tid [.hasty r.toExpr (packedBox result), .hasty guard.toExpr uninit2] ⊣⊢
      iprop(typeCtx tid [.hasty r.toExpr (packedBox result)] ∗ typeCtx tid [.hasty guard.toExpr uninit2]) :=
    type_ctx_append tid [.hasty r.toExpr (packedBox result)] [.hasty guard.toExpr uninit2]
  icases split.mp $$ HT with ⟨Hr, Hguard⟩
  ihave Hr := (type_ctx_value tid r (packedBox result)).mp $$ Hr
  ihave Hguard := (type_ctx_value tid guard uninit2).mp $$ Hguard
  iapply wp_delete_then E L tid 2 (uninitOwnership 2) (uninit_ownership_has_size 2)
    guard (.app k.toExpr []) jumpClosed post $$ HLft HE Hpool HL Hguard [Hr Hnext]
  iintro Hpool HL
  iapply Hnext $$ Hpool HL Hr

theorem wp_refcell_some (E : ExternalCtx) (L : LocalCtx) (α : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (k r guard : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗ packedBox (refmutType α ty) tid [guard] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refmutOption α ty) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireSome k.toExpr r.toExpr guard.toExpr) {{ post }} :=
  wp_refcell_guard_some E L (refmutType α ty) rfl tid k r guard post

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refcell_guard_none (E : ExternalCtx) (L : LocalCtx) (variant : PackedType GF) (width : variant.size = 2)
    (tid : NaInvPoolName) (k r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ((packedSum [packedUnit, variant])) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireNone k.toExpr r.toExpr) {{ post }} := by
  let result := (packedSum [packedUnit, variant])
  let types := [packedUnit, variant]
  let uninit3 : Ownership GF := boxOwnership 3 (uninitOwnership 3)
  have jumpClosed : (Expr.app k.toExpr []).Closed [] := by simp
  have sizeResult : result.size = 3 := by
    change 1 + max 0 (max variant.size 0) = 3
    rw [width]
    decide
  have write : ⊢ typedWrite E L uninit3 (packedSum types).size (packedSum types).own
      (packedBox result) :=
    by
      have sized : OwnershipHasSize result.own 3 := sizeResult ▸ owned_size result
      have shape : packedBox result = boxOwnership 3 result.own := by
        change boxOwnership result.size result.own = _
        rw [sizeResult]
      simpa only [show (packedSum types).size = 3 from sizeResult, shape] using
        (write_box E L 3 (uninitOwnership 3) result.own (uninit_ownership_has_size 3) sized)
  have instr := type_sum_unit_instr E L 0 types uninit3 (packedBox result) r.toExpr rfl write
  iintro #HLft #HE Hpool HL Hr Hnext
  iunfold refcellAcquireNone
  iapply wp_spawn_let .anon _ (.app k.toExpr []) jumpClosed
  ihave Hwrite := instr
  iunfold typedInstruction at Hwrite
  ihave Hwrite := Hwrite $$ %tid HLft HE Hpool HL [Hr]
  · iapply (type_ctx_value tid r uninit3).mpr $$ Hr
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨Hpool, HL, Hr⟩
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ Hpool HL
  iapply (type_ctx_value tid r (packedBox result)).mp $$ Hr

theorem wp_refcell_none (E : ExternalCtx) (L : LocalCtx) (α : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (k r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refmutOption α ty) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireNone k.toExpr r.toExpr) {{ post }} :=
  wp_refcell_guard_none E L (refmutType α ty) rfl tid k r post

omit [ElemG GF (constOF RefCellGhost)] in
theorem wp_refcell_guard_success (E : ExternalCtx) (L : LocalCtx) (variant : PackedType GF) (width : variant.size = 2)
    (tid : NaInvPoolName) (k r : Value) (base : Location) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      variant.own tid [.lit (.loc (base.shift 1)), .lit (.loc base)] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ((packedSum [packedUnit, variant])) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireSuccess k.toExpr r.toExpr (.lit (.loc base))) {{ post }} := by
  let bp := Expr.lit (.loc base)
  let tail := refmutInitialize bp (.var "ref") (refcellAcquireSome k.toExpr r.toExpr (.var "ref"))
  have tailClosed : tail.Closed ["ref"] := by simp [tail, bp]
  iintro #HLft #HE Hpool HL Hr Hloan Hnext
  iunfold refcellAcquireSuccess
  iapply wp_spawn_let (.named "ref") _ tail tailClosed
  ihave Hnew := type_new_instr (GF := GF) E L 2 (by decide)
  iunfold typedInstruction at Hnew
  ihave Hnew := Hnew $$ %tid HLft HE Hpool HL []
  · iunfold typeCtx
    itrivial
  iapply wp_wand $$ Hnew
  iintro %g ⟨Hpool, HL, Hguard⟩
  have two : (2 : Int).toNat = 2 := rfl
  isimp only [two] at Hguard
  ihave Hguard := (type_ctx_value tid g (boxOwnership 2 (uninitOwnership 2))).mp $$ Hguard
  cases g
  case' lit literal => cases literal
  case lit.loc loc =>
    let guard : Value := .lit (.loc loc)
    let addr := Expr.lit (.loc loc)
    let someCode := refcellAcquireSome k.toExpr r.toExpr guard.toExpr
    have reduced : Expr.substBinder (.named "ref") guard.toExpr tail =
        refmutInitialize bp addr someCode := by
      have addrGuard : guard.toExpr = addr := rfl
      simp [addrGuard, addr, tail, bp, someCode]
    isimp only [show (Value.lit (.loc loc)).toExpr = guard.toExpr from rfl, reduced]
    inext
    have closed : someCode.Closed [] := by simp [someCode, guard]
    iapply wp_refcell_guard_initialize variant width tid base loc someCode closed post $$ Hguard Hloan [Hpool HL Hr Hnext]
    iintro Hguard
    iapply wp_refcell_guard_some E L variant width tid k r guard post $$ HLft HE Hpool HL Hr Hguard Hnext
  all_goals
    iunfold boxOwnership at Hguard
    icases Hguard with ⟨⟩

theorem wp_refcell_success (E : ExternalCtx) (L : LocalCtx) (α : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (k r : Value) (base : Location) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      refmutOwnership α ty tid [.lit (.loc (base.shift 1)), .lit (.loc base)] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refmutOption α ty) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireSuccess k.toExpr r.toExpr (.lit (.loc base))) {{ post }} :=
  wp_refcell_guard_success E L (refmutType α ty) rfl tid k r base post

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
