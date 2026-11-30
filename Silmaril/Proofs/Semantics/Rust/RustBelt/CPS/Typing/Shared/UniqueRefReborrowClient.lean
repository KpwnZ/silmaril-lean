module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Reborrow.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.BeginLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.UniqueRef
open CPS.Typing.Borrow (LocalLifetimeIncl)
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private def reversedIntegerOwnership : Ownership GF := fun _ vs =>
  iprop(⌜∃ z : Int, [.lit (.int z)] = vs⌝)

private def integerLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

private def reversedIntegerLayout : FracturedCopyLayout GF where
  size := 1
  own := reversedIntegerOwnership
  own_size := by
    intro tid vs
    unfold reversedIntegerOwnership
    iintro %shape
    obtain ⟨_, rfl⟩ := shape
    ipureintro
    rfl
  own_copy := by
    intro tid vs
    unfold reversedIntegerOwnership
    infer_instance

private theorem integer_layout_subtype (L : LocalCtx) (source target : FracturedCopyLayout GF)
    (size : source.size = target.size)
    (convert : ∀ tid vs, source.own tid vs ⊢ target.own tid vs) :
    subtype [] L (packPointee (copyLayoutSharing source) source.size source.own_size)
      (packPointee (copyLayoutSharing target) target.size target.own_size) := by
  intro q
  iintro _ !> _
  have fields :
      type_incl (packPointee (copyLayoutSharing source) source.size source.own_size)
        (packPointee (copyLayoutSharing target) target.size target.own_size) =
      iprop(⌜source.size = target.size⌝ ∗
        (□ ∀ tid vs, source.own tid vs -∗ target.own tid vs) ∗
        (□ ∀ κ tid l, fracturedShared source.own κ tid l -∗ fracturedShared target.own κ tid l)) := rfl
  rw [fields]
  isplitl []
  · ipureintro
    exact size
  isplitl []
  · iintro !> %tid %vs Hown
    iapply convert tid vs $$ Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%vs, Hcells, Hown⟩
  iexists vs
  iframe Hcells
  inext
  iapply convert tid vs $$ Hown

private theorem integer_eqtype (L : LocalCtx) :
    eqtype [] L (packPointee (copyLayoutSharing (integerLayout (GF := GF))) 1 integerLayout.own_size)
      (packPointee (copyLayoutSharing reversedIntegerLayout) 1 reversedIntegerLayout.own_size) := by
  constructor
  · refine integer_layout_subtype L integerLayout reversedIntegerLayout rfl ?_
    intro tid vs
    change (integerOwnership (GF := GF)) tid vs ⊢ reversedIntegerOwnership tid vs
    unfold integerOwnership reversedIntegerOwnership
    iintro %shape
    obtain ⟨z, h⟩ := shape
    ipureintro
    exact ⟨z, h.symm⟩
  · refine integer_layout_subtype L reversedIntegerLayout integerLayout rfl ?_
    intro tid vs
    change (reversedIntegerOwnership (GF := GF)) tid vs ⊢ integerOwnership tid vs
    unfold integerOwnership reversedIntegerOwnership
    iintro %shape
    obtain ⟨z, h⟩ := shape
    ipureintro
    exact ⟨z, h.symm⟩

private def reborrowBody (p rhs k : Value) : Expr :=
  .letIn .anon (.write .na1 p.toExpr rhs.toExpr)
    (.letIn .anon endLifetimeExpr
      (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"])))

private theorem reborrow_body_closed (p rhs k : Value) : (reborrowBody p rhs k).Closed [] := by
  have closedValue (w : Value) (scope : List String) : w.toExpr.isClosed scope = true :=
    closed_weaken _ w.closed (by simp)
  simp [reborrowBody, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
    Binder.names, Binder.name?, List.filterMap, closedValue]

private theorem reborrow_write_end_read_child (parent child : Lft) (p rhs k : Value)
    (frame : TypeCtx GF) :
    let original := TypeCtxEntry.hasty p.toExpr (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [original, .hasty args[0].toExpr integerOwnership] ++ frame⟩
    (⊢ typedBody [] [(child, [parent]), (parent, [])] [ret]
      (frame ++ [original, .hasty rhs.toExpr integerOwnership]) (reborrowBody p rhs k)) := by
  let P : LocalCtx := [(parent, [])]
  let L : LocalCtx := (child, [parent]) :: P
  let intTy := packPointee (copyLayoutSharing (integerLayout (GF := GF))) 1 integerLayout.own_size
  let convertedTy := packPointee (copyLayoutSharing (reversedIntegerLayout (GF := GF))) 1
    reversedIntegerLayout.own_size
  let parentOwn := uniqOwnership parent (integerOwnership (GF := GF))
  let childOwn := uniqOwnership child (reversedIntegerOwnership (GF := GF))
  let original : TypeCtxEntry GF := .hasty p.toExpr parentOwn
  let borrowed : TypeCtxEntry GF := .hasty p.toExpr childOwn
  let blocked : TypeCtxEntry GF := .blocked p.toExpr child parentOwn
  let argument : TypeCtxEntry GF := .hasty rhs.toExpr integerOwnership
  let ret : ContCtxEntry GF := ⟨k, P, 1, fun args =>
    [original, .hasty args[0].toExpr integerOwnership] ++ frame⟩
  let jump := Expr.app k.toExpr [.var "result"]
  let resume := Expr.letIn (.named "result") (.read .na1 p.toExpr) jump
  let endChild := Expr.letIn .anon endLifetimeExpr resume
  have closedValue (w : Value) (scope : List String) : w.toExpr.isClosed scope = true :=
    closed_weaken _ w.closed (by simp)
  have closedJump : jump.Closed ["result"] := by
    simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, closedValue]
  have closedResume : resume.Closed [] := by
    simp [resume, jump, Expr.Closed, Expr.isClosed, Expr.areClosed, Expr.letIn,
      Binder.names, Binder.name?, List.filterMap, closedValue]
  have closedEnd : endChild.Closed [] := by
    simpa [endChild, endLifetimeExpr, Expr.Closed, Expr.isClosed, Expr.areClosed, Expr.letIn,
      Binder.names, Binder.name?, List.filterMap] using closedResume
  have included : LocalLifetimeIncl (GF := GF) [] L child parent :=
    lctx_lft_incl_local [] L child parent [parent] (by simp [L]) (by simp)
  have childAlive : LocalLifetimeAlive (GF := GF) [] L child := by
    have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
      lctx_lft_alive_local [] L parent [] (by simp [L, P]) (by simp)
    apply lctx_lft_alive_local [] L child [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  have same : eqtype [] L intTy convertedTy := integer_eqtype L
  have pointer := tctx_extract_hasty_reborrow [] L p.toExpr convertedTy intTy parent child [argument]
    included ⟨same.2, same.1⟩
  have extractPtr : TypeCtxExtractHasty [] L p.toExpr childOwn (frame ++ [original, argument])
      (frame ++ [blocked, argument]) :=
    tctx_extract_hasty_frame [] L p.toExpr childOwn frame pointer
  have argSubtype : OwnershipSubtype [] L integerOwnership reversedIntegerOwnership 1 1 :=
    subtype_ownership [] L intTy convertedTy same.1
  have extractArg : TypeCtxExtractHasty [] L rhs.toExpr reversedIntegerOwnership
      (frame ++ [blocked, argument]) (frame ++ [blocked]) :=
    tctx_extract_hasty_frame [] L rhs.toExpr reversedIntegerOwnership frame
      (tctx_extract_hasty_further [] L rhs.toExpr reversedIntegerOwnership blocked
        (tctx_extract_hasty_here [] L rhs.toExpr rhs.toExpr integerOwnership reversedIntegerOwnership
          [] rfl argSubtype))
  have extract := tctx_extract_ctx_hasty [] L p.toExpr childOwn extractPtr
    (tctx_extract_ctx_hasty [] L rhs.toExpr reversedIntegerOwnership extractArg
      (tctx_extract_ctx_nil [] L (frame ++ [blocked])))
  change ⊢ typedBody [] L [ret] (frame ++ [original, argument])
    (.letIn .anon (.write .na1 p.toExpr rhs.toExpr) endChild)
  iapply type_assign_uniq_extract [] L [ret] _ (frame ++ [blocked]) child reversedIntegerOwnership
    reversedIntegerLayout.own_size childAlive p.toExpr rhs.toExpr endChild closedEnd extract
  have unblockTail (front : TypeCtx GF) :
      UnblockTctx child (front ++ [blocked]) (front ++ [original]) := by
    induction front with
    | nil =>
      change UnblockTctx child [blocked] [original]
      dsimp only [blocked, original]
      infer_instance
    | cons entry tail ih =>
      exact unblock_tctx_cons child entry (tail := ih)
  iapply type_endlft [] P [ret] (borrowed :: (frame ++ [blocked])) (borrowed :: (frame ++ [original]))
    child [parent] resume closedResume (unblock_tctx_cons child borrowed (tail := unblockTail frame))
  have parentAlive : LocalLifetimeAlive (GF := GF) [] P parent :=
    lctx_lft_alive_local [] P parent [] (by simp [P]) (by simp)
  have extractParent : TypeCtxExtractHasty [] P p.toExpr parentOwn
      (borrowed :: (frame ++ [original])) (borrowed :: frame) := by
    have extract := tctx_extract_hasty_frame [] P p.toExpr parentOwn frame
      (tctx_extract_hasty_here_eq [] P p.toExpr p.toExpr parentOwn [] rfl)
    rw [List.append_nil] at extract
    exact tctx_extract_hasty_further [] P p.toExpr parentOwn borrowed extract
  iapply type_deref_uniq_extract [] P [ret] _ (borrowed :: frame) parent integerOwnership
    integerOwnership_persistent integer_ownership_has_size parentAlive p.toExpr (.named "result")
    jump closedJump extractParent
  iintro %v
  have fixed : k.toExpr.subst "result" v.toExpr = k.toExpr :=
    subst_eq_self_of_closed _ "result" v.toExpr k.closed (by simp)
  have bind : Expr.substBinder (.named "result") v.toExpr jump = .app k.toExpr [v.toExpr] := by
    simp [jump, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bind]
  let result : TypeCtxEntry GF := .hasty v.toExpr integerOwnership
  have keep : TypeCtxIncl [] P (original :: result :: borrowed :: frame) (original :: result :: frame) := by
    intro tid q
    simp only [typeCtx]
    iintro _ _ HL ⟨Hparent, Hvalue, _, Hframe⟩
    imodintro
    iframe HL Hparent Hvalue Hframe
  iapply typed_body_tctx_incl [] P [ret] keep (.app k.toExpr [v.toExpr])
  exact typed_body_jump [] [ret] ret #v[v] List.mem_cons_self

theorem reborrow_write_end_read (parent : Lft) (fresh : AtomicLft) (p rhs k : Value)
    (frame : TypeCtxEntry GF) :
    let child := lft_intersect parent ({fresh} : Lft)
    let original := TypeCtxEntry.hasty p.toExpr (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [original, .hasty args[0].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] [(child, [parent]), (parent, [])] [ret]
      [frame, original, .hasty rhs.toExpr integerOwnership]
      (.letIn .anon (.write .na1 p.toExpr rhs.toExpr)
        (.letIn .anon endLifetimeExpr
          (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"]))))) :=
  reborrow_write_end_read_child parent (lft_intersect parent ({fresh} : Lft)) p rhs k [frame]

theorem newlft_reborrow_write_end_read (parent : Lft) (p k : Value) (n : Int)
    (frame : TypeCtx GF) :
    let original := TypeCtxEntry.hasty p.toExpr (uniqOwnership parent integerOwnership)
    let ret : ContCtxEntry GF := ⟨k, [(parent, [])], 1, fun args =>
      [original, .hasty args[0].toExpr integerOwnership] ++ frame⟩
    (⊢ typedBody [] [(parent, [])] [ret] (frame ++ [original])
      (.letIn .anon newLifetimeExpr
        (.letIn .anon (.write .na1 p.toExpr (.lit (.int n)))
          (.letIn .anon endLifetimeExpr
            (.letIn (.named "result") (.read .na1 p.toExpr) (.app k.toExpr [.var "result"])))))) := by
  let P : LocalCtx := [(parent, [])]
  let original : TypeCtxEntry GF := .hasty p.toExpr (uniqOwnership parent integerOwnership)
  let ret : ContCtxEntry GF := ⟨k, P, 1, fun args =>
    [original, .hasty args[0].toExpr integerOwnership] ++ frame⟩
  let rhs : Value := .lit (.int n)
  let argument : TypeCtxEntry GF := .hasty rhs.toExpr integerOwnership
  let body := reborrowBody p rhs k
  change ⊢ typedBody [] P [ret] (frame ++ [original]) (.letIn .anon newLifetimeExpr body)
  iapply type_newlft [] P [ret] (frame ++ [original]) [parent] body (reborrow_body_closed p rhs k)
  iintro %child
  let L : LocalCtx := (child, [parent]) :: P
  have addLiteral : TypeCtxIncl [] L (frame ++ [original]) (frame ++ [original, argument]) := by
    intro tid q
    have literal : ⊢ typeCtxEntry tid argument := by
      change ⊢ typeCtxEntry tid (.hasty rhs.toExpr integerOwnership)
      iapply (tctx_hasty_val' tid rhs.toExpr rhs integerOwnership rfl).mpr
      iunfold integerOwnership
      ipureintro
      exact ⟨n, rfl⟩
    have add : typeCtx tid (frame ++ [original]) ⊢ typeCtx tid (frame ++ [original, argument]) := by
      induction frame with
      | nil =>
        simp only [List.nil_append, typeCtx]
        iintro ⟨Hparent, _⟩
        iframe Hparent
        isplitl []
        · iapply literal
        · itrivial
      | cons entry tail ih =>
        simp only [List.cons_append, typeCtx]
        iintro ⟨Hentry, HT⟩
        iframe Hentry
        iapply ih $$ HT
    iintro _ _ HL HT
    imodintro
    iframe HL
    iapply add $$ HT
  iapply typed_body_tctx_incl [] L [ret] addLiteral body
  exact reborrow_write_end_read_child parent child p rhs k frame

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
