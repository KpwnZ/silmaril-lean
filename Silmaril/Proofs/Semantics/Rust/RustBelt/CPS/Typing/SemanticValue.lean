module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

private theorem evalPath_value (v : Value) : evalPath v.toExpr = some v := by
  cases v <;> exact toValue_toExpr _

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem type_ctx_value (tid : NaInvPoolName) (v : Value) (own : Ownership GF) :
    typeCtx tid [.hasty v.toExpr own] ⊣⊢ own tid [v] := by
  constructor
  · iunfold typeCtx, typeCtxEntry
    iintro ⟨⟨%w, %eval, Hown⟩, _⟩
    have eq : v = w := Option.some.inj ((evalPath_value v).symm.trans eval)
    subst w
    iexact Hown
  · iunfold typeCtx, typeCtxEntry
    iintro Hown
    isplitl [Hown]
    · iexists v
      iframe
      ipureintro
      exact evalPath_value v
    · iunfold typeCtx
      itrivial

theorem box_unit_ownership (tid : NaInvPoolName) (v : Value) :
    boxOwnership 0 unitOwnership tid [v] ⊣⊢ boxUnitOwn v := by
  cases v
  case' lit literal => cases literal
  case lit.loc l =>
    constructor
    · iintro _
      iunfold boxUnitOwn
      ipureintro
      exact ⟨l, rfl⟩
    · iintro _
      isimp only [boxOwnership]
      isplitl []
      · inext
        iexists []
        iunfold mapstoVec, unitOwnership
        itrivial
      · inext
        itrivial
  all_goals
    constructor
    · iunfold boxOwnership
      iintro ⟨⟩
    · iunfold boxUnitOwn
      iintro %h
      obtain ⟨_, h⟩ := h
      cases h

private theorem return_ctx_from_main_cont (tid : NaInvPoolName) (κ : Lft) (k : Value) :
    mainCont κ k tid ⊢ contCtx tid [returnCont κ k (boxOwnership 0 unitOwnership)] := by
  iunfold mainCont, contCtx
  iintro Hmain %x %mem
  have eq : x = returnCont κ k (boxOwnership 0 unitOwnership) := List.mem_singleton.mp mem
  subst x
  iunfold contCtxEntry
  isimp only [returnCont]
  iintro %args Htid Hlocal Harg
  change Vector Value 1 at args
  have h : args = Vector.singleton args[0] := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  have hargs : args.toList = [args[0]] := congrArg Vector.toList h
  isimp only [hargs, List.map_cons, List.map_nil]
  iapply Hmain $$ %args[0] Htid Hlocal
  iapply (box_unit_ownership tid args[0]).mp
  iapply (type_ctx_value tid args[0] (boxOwnership 0 unitOwnership)).mp $$ Harg

private theorem main_type_ownership (tid : NaInvPoolName) (v : Value) :
    mainType tid [v] ⊢ mainOwn v := by
  iunfold mainType, nullaryFnOwnership, mainOwn
  iintro ⟨%self, %ret, %body, %closed, %eq, Hbody⟩
  have eq' : v = Value.recursive self [ret] body closed := List.cons.inj eq |>.1
  iexists self, ret, body, closed
  isplit
  · ipureintro
    exact eq'
  · inext
    iintro %κ %k
    ihave #Hbody := Hbody $$ %() %κ %k
    imodintro
    iunfold mainBody
    iintro %tid' HLft Htid Hlocal Hcont
    iunfold typedBody at Hbody
    iapply Hbody $$ %tid' HLft [] Htid Hlocal [Hcont] []
    · iunfold externalCtx
      itrivial
    · iapply return_ctx_from_main_cont $$ Hcont
    · iunfold typeCtx
      itrivial

theorem typed_val_main {main : Value} (typed : TypedVal (GF := GF) main mainType) :
    TypedMain (GF := GF) main := by
  intro L
  change ⊢ ∀ tid : NaInvPoolName, lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
    WP main.toExpr {{ v, NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗ mainOwn v }}
  ihave Htyped := typed [] L
  iunfold typedInstruction at Htyped
  iintro %tid HLft Htid Hlocal
  ihave Hwp := Htyped $$ %tid HLft [] Htid Hlocal []
  · iunfold externalCtx
    itrivial
  · iunfold typeCtx
    itrivial
  iapply wp_wand $$ Hwp
  iintro %v ⟨Htid, Hlocal, Hresult⟩
  iframe
  iapply main_type_ownership tid v
  iapply (type_ctx_value tid v mainType).mp $$ Hresult

theorem typed_body_jump (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (args : Vector Value x.arity) (mem : x ∈ C) :
    ⊢ typedBody E x.lifetimes C (x.inputs args)
      (Expr.app x.continuation.toExpr (args.toList.map Value.toExpr)) := by
  iunfold typedBody, contCtx
  iintro %tid _ _ Htid Hlocal Hcont Hargs
  ihave Hjump := Hcont $$ %x %mem
  iunfold contCtxEntry at Hjump
  iapply Hjump $$ %args Htid Hlocal Hargs

theorem typed_val_nullary {A : Type} (E : A → Lft → ExternalCtx) (size : A → Nat)
    (own : A → Ownership GF) (self ret : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, ret]))
    (typed : ∀ (x : A) (κ : Lft) (k : Value),
      ⊢ typedBody (E x κ) [(κ, [])] [returnCont κ k (boxOwnership (size x) (own x))]
        [] (unaryBody self ret body k)) :
    TypedVal (.recursive self [ret] body closed) (nullaryFnOwnership E size own) := by
  intro E' L
  iunfold typedInstruction
  iintro %tid _ _ Htid Hlocal _
  let fn := Value.recursive self [ret] body closed
  iapply wp_value (show Language.IntoVal fn.toExpr fn from ⟨rfl⟩)
  iframe
  iapply (type_ctx_value tid _ (nullaryFnOwnership E size own)).mpr
  iunfold nullaryFnOwnership
  iexists self, ret, body, closed
  isplit
  · ipureintro
    rfl
  · inext
    iintro %x %κ %k !>
    iapply typed x κ k

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
