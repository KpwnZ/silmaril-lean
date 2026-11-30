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

private theorem identity_typed (source target : PackedType GF) (src : TyWf source)
    (dst : TyWf target) (box : packedBox source = packedBox target) :
    TypedVal cellNew (packedUnaryFunction (cellUnaryParams source target src dst)).own := by
  let sig := cellUnaryParams source target src dst
  let fp := fun _ : Unit => sig
  let params := Vector.singleton (.named "x" : Binder)
  have body (x : Unit) (κ : Lft) (k : Value) (args : Vector Value 1) :
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args)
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
    have inputs : functionInputs (fp x) args = [.hasty args[0].toExpr (packedBox target)] := by
      unfold functionInputs
      rw [list]
      change [TypeCtxEntry.hasty args[0].toExpr (packedBox source)] = _
      rw [box]
    rw [reduced, inputs]
    let ret := returnCont κ k (packedBox target)
    change ⊢ typedBody (sig.external κ) [(κ, [])] [ret]
      [.hasty args[0].toExpr (packedBox target)] (.app k.toExpr [args[0].toExpr])
    exact typed_body_jump (sig.external κ) [ret] ret (Vector.singleton args[0]) List.mem_cons_self
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool Hlocal _
  iapply wp_value (show Language.IntoVal cellNew.toExpr cellNew from ⟨rfl⟩)
  iframe Hpool Hlocal
  iapply (type_ctx_value tid cellNew (packedUnaryFunction sig).own).mpr
  have own : (packedUnaryFunction sig).own = functionOwnership fp := rfl
  isimp only [own]
  have typed := function_value_own fp .anon (.named "return") params cellIdentityBody rfl body tid
  change ⊢ functionOwnership fp tid [cellNew] at typed
  iapply typed

theorem cell_new_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellNew (packedUnaryFunction (cellUnaryParams ty (cellType ty) wf (cellWf ty wf))).own :=
  identity_typed ty (cellType ty) wf (cellWf ty wf) rfl

theorem cell_into_inner_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellIntoInner
      (packedUnaryFunction (cellUnaryParams (cellType ty) ty (cellWf ty wf) wf)).own :=
  identity_typed (cellType ty) ty (cellWf ty wf) wf rfl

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
