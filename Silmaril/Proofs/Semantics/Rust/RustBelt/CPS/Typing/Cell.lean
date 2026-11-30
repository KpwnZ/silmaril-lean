module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Operational (Location)
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem cell_identity_own {A : Type} (fp : A → FunctionParams GF 1)
    (box : ∀ a, packedBox (fp a).args[0] = packedBox (fp a).result) (tid : NaInvPoolName) :
    ⊢ functionOwnership fp tid [cellNew] := by
  let params := Vector.singleton (.named "x" : Binder)
  have body (a : A) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp a).external κ) [(κ, [])] [returnCont κ k (packedBox (fp a).result)]
        (functionInputs (fp a) args)
        (functionBody .anon (.named "return") params cellIdentityBody rfl k args) := by
    have single : args = Vector.singleton args[0] := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have list : args.toList = [args[0]] := congrArg Vector.toList single
    have reduced : functionBody .anon (.named "return") params cellIdentityBody rfl k args =
        .app k.toExpr [args[0].toExpr] := by
      unfold functionBody
      rw [list]
      have fixed := subst_eq_self_of_closed _ "return" k.toExpr (args[0]).closed (by simp)
      simp [cellIdentityBody, params, Expr.substValues, Expr.substList, Expr.substBinder,
        Expr.subst, Expr.substEach, fixed]
    have arg : (fp a).args = Vector.singleton (fp a).args[0] := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have input : (fp a).args.toList = [(fp a).args[0]] := congrArg Vector.toList arg
    have inputs : functionInputs (fp a) args =
        [.hasty args[0].toExpr (packedBox (fp a).result)] := by
      unfold functionInputs
      rw [list, input]
      change [TypeCtxEntry.hasty args[0].toExpr (packedBox (fp a).args[0])] = _
      rw [box a]
    rw [reduced, inputs]
    let ret := returnCont κ k (packedBox (fp a).result)
    exact typed_body_jump ((fp a).external κ) [ret] ret (Vector.singleton args[0]) List.mem_cons_self
  exact function_value_own fp .anon (.named "return") params cellIdentityBody rfl body tid

theorem cell_identity_typed {A : Type} (fp : A → FunctionParams GF 1)
    (box : ∀ a, packedBox (fp a).args[0] = packedBox (fp a).result) :
    TypedVal cellNew (functionOwnership fp) := by
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool Hlocal _
  iapply wp_value (show Language.IntoVal cellNew.toExpr cellNew from ⟨rfl⟩)
  iframe Hpool Hlocal
  iapply (type_ctx_value tid cellNew (functionOwnership fp)).mpr
  iapply cell_identity_own fp box tid

theorem cell_new_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellNew (packedUnaryFunction (cellUnaryParams ty (cellType ty) wf (cellWf ty wf))).own :=
  cell_identity_typed (fun _ : Unit => cellUnaryParams ty (cellType ty) wf (cellWf ty wf))
    (fun _ => rfl)

theorem cell_into_inner_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellIntoInner
      (packedUnaryFunction (cellUnaryParams (cellType ty) ty (cellWf ty wf) wf)).own :=
  cell_identity_typed (fun _ : Unit => cellUnaryParams (cellType ty) ty (cellWf ty wf) wf)
    (fun _ => rfl)

theorem wp_cell_bool_store (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ⊆ E) (hNE : ↑(shrCellN l) ⊆ E) (hNF : ↑(shrCellN l) ⊆ F) :
    ⊢ lftCtx -∗ ▷ ownedCells l (boolPacked (GF := GF)).own tid -∗
      lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗
        WP (Expr.write .na1 (.lit (.loc l)) (.lit (.int 1))) @ E {{ v,
          ⌜v = .lit .poison⌝ ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F ∗
          (lft_dead G.atomicName κ ={E}=∗ ▷ ownedCells l (boolPacked (GF := GF)).own tid) }} := by
  let ty := boolPacked (GF := GF)
  let P := ownedCells l ty.own tid
  iintro #HLft Hpayload Htok Hpool
  iapply fupd_wp
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod bor_create G.atomicName G.intersectionName κ P E hE $$ Hctx Hpayload with ⟨Hbor, Hdead⟩
  have share : ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ P -∗ lft_tok G.atomicName q κ ={E}=∗
      naBorrow κ tid (shrCellN l) P ∗ lft_tok G.atomicName q κ :=
    (cellType ty).toPointee.share κ tid l q E hE
  imod share $$ HLft Hbor Htok with ⟨Hshared, Htok⟩
  imod na_bor_acc κ tid (shrCellN l) P q E F hE hNE hNF $$ HLft Hshared Htok Hpool with
    ⟨Hopened, Hpool, Hclose⟩
  iunfold P, ownedCells at Hopened
  icases Hopened with ⟨%vs, Hcells, Hown⟩
  have sized : ty.own tid vs ⊢ ⌜vs.length = 1⌝ := owned_size ty tid vs
  ihave Hsize : iprop(▷ ⌜vs.length = 1⌝) $$ [Hown]
  · inext
    iapply sized $$ Hown
  imod Hsize with %len
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  iapply wp_fupd
  ihave Hwrite := wp_write_na (GF := GF) E l old
    (show (Expr.lit (.int 1)).toValue = some (.lit (.int 1)) from rfl) $$ Hcell
  iapply wp_wand $$ Hwrite
  iintro %v ⟨%eq, Hcell⟩
  imod Hclose $$ [Hcell] Hpool with ⟨Htok, Hpool⟩
  · inext
    iunfold P, ownedCells
    iexists [.lit (.int 1)]
    have own : ty.own tid [.lit (.int 1)] = boolOwnership tid [.lit (.int 1)] := rfl
    isimp only [mapstoVec, own]
    iframe Hcell
    iunfold boolOwnership
    ipureintro
    exact Or.inr rfl
  imodintro
  iframe Htok Hpool Hdead
  ipureintro
  exact eq

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
