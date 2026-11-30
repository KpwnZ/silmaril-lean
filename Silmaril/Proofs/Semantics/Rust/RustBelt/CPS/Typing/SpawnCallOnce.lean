module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem external_append (left right : ExternalCtx) :
    externalCtx (GF := GF) (left ++ right) ⊣⊢ iprop(externalCtx left ∗ externalCtx right) := by
  induction left with
  | nil =>
    change externalCtx right ⊣⊢ iprop(⌜True⌝ ∗ externalCtx right)
    constructor
    · iintro H
      iframe H
    · iintro ⟨_, H⟩
      iexact H
  | cons entry left ih =>
    change iprop(lifetimeIncl entry.1 entry.2 ∗ externalCtx (left ++ right)) ⊣⊢
      iprop((lifetimeIncl entry.1 entry.2 ∗ externalCtx left) ∗ externalCtx right)
    exact (sep_congr .rfl ih).trans sep_assoc.symm

private theorem external_sublist {source target : ExternalCtx} (h : List.Sublist target source) :
    externalCtx (GF := GF) source ⊢ externalCtx target := by
  induction h with
  | slnil => exact .rfl
  | cons entry _ ih =>
    change iprop(lifetimeIncl entry.1 entry.2 ∗ externalCtx _) ⊢ _
    iintro ⟨_, Hrest⟩
    iapply ih $$ Hrest
  | cons_cons entry _ ih =>
    change iprop(lifetimeIncl entry.1 entry.2 ∗ externalCtx _) ⊢
      iprop(lifetimeIncl entry.1 entry.2 ∗ externalCtx _)
    iintro ⟨Hentry, Hrest⟩
    iframe Hentry
    iapply ih $$ Hrest

theorem spawn_call_once_external_sat (fty retty : PackedType GF) (fwf : TyWf fty)
    (rwf : TyWf retty) (parent call : Lft) :
    ExternalCtxSat (GF := GF) (spawnFunctionExternal fty retty fwf rwf parent) []
      ((spawnCallOnceParams fty retty fwf rwf).external call) := by
  let fStatic := ty_outlives_E fwf static
  let rStatic := ty_outlives_E rwf static
  let fParent := ty_outlives_E fwf parent
  let rParent := ty_outlives_E rwf parent
  let E := spawnFunctionExternal fty retty fwf rwf parent
  have staticPrefix : List.Sublist (fStatic ++ rStatic) E := List.sublist_append_left _ _
  have parentSuffix : List.Sublist (fwf.wfE ++ fParent ++ rwf.wfE ++ rParent) E :=
    List.sublist_append_right _ _
  have fWf : List.Sublist fwf.wfE E :=
    (List.sublist_append_left _ _).trans <|
      (List.sublist_append_left _ _).trans <| (List.sublist_append_left _ _).trans parentSuffix
  have rWf : List.Sublist rwf.wfE E :=
    (List.sublist_append_right (fwf.wfE ++ fParent) rwf.wfE).trans <|
      (List.sublist_append_left _ _).trans parentSuffix
  have incl : Borrow.LocalLifetimeIncl (GF := GF) E [] call static := by
    intro q
    iintro _ !> _
    have h := lft_intersect_incl_r (GF := GF) G.atomicName call static
    have identity : lft_intersect call static = call := by
      simp only [lft_intersect, static, disjUnion_empty_right]
    rw [identity] at h
    iapply h
  have outF := ty_outlives_E_elctx_sat E [] fty fwf call static
    ((List.sublist_append_left fStatic rStatic).trans staticPrefix).subperm incl
  have outR := ty_outlives_E_elctx_sat E [] retty rwf call static
    ((List.sublist_append_right fStatic rStatic).trans staticPrefix).subperm incl
  intro q
  iintro HL
  ihave #HoutF := outF q $$ HL
  ihave #HoutR := outR q $$ HL
  iintro !> #HE
  have target : (spawnCallOnceParams fty retty fwf rwf).external call =
      fwf.wfE ++ ty_outlives_E fwf call ++ rwf.wfE ++ ty_outlives_E rwf call := rfl
  isimp only [target]
  iapply (external_append _ _).mpr
  isplitl []
  · iapply (external_append _ _).mpr
    isplitl []
    · iapply (external_append _ _).mpr
      isplitl []
      · iapply external_sublist fWf $$ HE
      · iapply HoutF $$ HE
    · iapply external_sublist rWf $$ HE
  · iapply HoutR $$ HE

private theorem finish_handoff (ty : Packed.PackedType GF) (send : Packed.Send ty)
    (parent : NaInvPoolName) (finish handle : Value) :
    spawnFinishResult ty parent finish handle ⊢ callResult ty 1 (spawnFinishCont finish handle) := by
  iunfold spawnFinishResult, callResult
  iintro Hfinish %child %r Hpool _ Hresult
  iunfold spawnFinishCont
  iapply wp_rec_one .anon (.named "r") (spawnFinishBody finish handle) _ r
  inext
  have f := subst_eq_self_of_closed _ "r" r.toExpr finish.closed (by simp)
  have c := subst_eq_self_of_closed _ "r" r.toExpr handle.closed (by simp)
  have reduced : unaryBody .anon (.named "r") (spawnFinishBody finish handle) r =
      .app finish.toExpr [handle.toExpr, r.toExpr] := by
    simp [unaryBody, spawnFinishBody, Expr.substBinder, Expr.subst, Expr.substEach, f, c]
  isimp only [reduced]
  iapply Hfinish $$ %child %r Hpool
  iunfold packedBox at Hresult
  iunfold packedBox
  iapply box_ownership_send ty.size ty.own send child parent [r] $$ Hresult

theorem wp_call_once_in_child (E : ExternalCtx) (sig : FunctionParams GF 1)
    (parent child : NaInvPoolName) (f arg k : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) E [] (sig.external κ))
    (sendArg : Send sig.args[0]) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own child ⊤ -∗
      functionOwnership (fun _ : Unit => sig) parent [f] -∗ packedBox sig.args[0] parent [arg] -∗
      callResult sig.result 1 k -∗ WP (callValues f (Vector.singleton arg) k) {{ _v, True }} := by
  iintro #HLft #HE Hchild Hfn Harg Hret
  have fnSend : functionOwnership (fun _ : Unit => sig) parent [f] =
      functionOwnership (fun _ : Unit => sig) child [f] := rfl
  isimp only [fnSend] at Hfn
  iapply type_call_iris_values E () (fun _ => sig) (Vector.singleton arg) 1 child f k env $$
    HLft HE Hchild [] Hfn [Harg] Hret
  · iapply lft_tok_static
  · have single : sig.args = Vector.singleton sig.args[0] := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (Vector.getElem_singleton _).symm
    have inputs : functionInputs sig (Vector.singleton arg) =
        [.hasty arg.toExpr (packedBox sig.args[0])] := by
      unfold functionInputs
      rw [show sig.args.toList = [sig.args[0]] from congrArg Vector.toList single]
      rfl
    isimp only [inputs]
    iapply (type_ctx_value child arg (packedBox sig.args[0])).mpr
    iunfold packedBox at Harg
    iunfold packedBox
    iapply box_ownership_send _ _ sendArg parent child [arg] $$ Harg

theorem wp_fork_call_once (E : ExternalCtx) (sig : FunctionParams GF 1) (parent : NaInvPoolName)
    (f arg finish handle : Value) (frame : IProp GF)
    (env : ∀ κ, Packed.ExternalCtxSat (GF := GF) E [] (sig.external κ))
    (sendArg : Packed.Send sig.args[0]) (sendResult : Packed.Send sig.result) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗
      functionOwnership (fun _ : Unit => sig) parent [f] -∗ packedBox sig.args[0] parent [arg] -∗
      spawnFinishResult sig.result parent finish handle -∗ frame -∗
      WP (Expr.fork (callValues f (Vector.singleton arg) (spawnFinishCont finish handle)))
        {{ w, ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own parent ⊤ ∗ frame }} := by
  iintro #HLft #HE Hparent Hfn Harg Hfinish Hframe
  iapply wp_fork_fupd ⊤
  inext
  imod alloc_child_pool ⊤ parent $$ Hparent with ⟨%child, %_fresh, Hparent, Hchild⟩
  imodintro
  isplitl [Hchild Hfn Harg Hfinish]
  · let k := spawnFinishCont finish handle
    iapply wp_call_once_in_child E sig parent child f arg k env sendArg $$
      HLft HE Hchild Hfn Harg [Hfinish]
    iapply finish_handoff sig.result sendResult parent finish handle $$ Hfinish
  · iframe Hparent Hframe
    ipureintro
    rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
