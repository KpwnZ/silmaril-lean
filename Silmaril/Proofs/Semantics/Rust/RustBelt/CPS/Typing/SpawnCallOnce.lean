module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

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
    have fnSend : functionOwnership (fun _ : Unit => sig) parent [f] =
        functionOwnership (fun _ : Unit => sig) child [f] := rfl
    isimp only [fnSend] at Hfn
    iapply type_call_iris_values E () (fun _ => sig) (Vector.singleton arg) 1 child f k env $$
      HLft HE Hchild [] Hfn [Harg] [Hfinish]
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
    · iapply finish_handoff sig.result sendResult parent finish handle $$ Hfinish
  · iframe Hparent Hframe
    ipureintro
    rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
