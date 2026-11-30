module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedJoin.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime Packed Shared

variable {GF : BundledGFunctors} [G : TypeG GF] [TokenG GF]
local bi (IProp GF)

private def joinIntLayout : FracturedCopyLayout GF where
  size := 1
  own := fun _ vs => iprop(⌜∃ n : Int, vs = [.lit (.int n)]⌝)
  own_size := by
    intro tid vs
    iintro %h
    obtain ⟨_, rfl⟩ := h
    ipureintro
    rfl
  own_copy := by
    intro tid vs
    infer_instance

noncomputable def joinSharedInteger : PackedType GF :=
  sharedRef static (packPointee (copyLayoutSharing joinIntLayout) 1 joinIntLayout.own_size)

private noncomputable def sharedIntegerWf : TyWf (joinSharedInteger (GF := GF)) :=
  sharedRefWf static _ ⟨[], []⟩

/-- Call the typed join with a boxed handle for a shared integer reference.
The call derives both outlives entries, ends its fresh lifetime, and passes
the caller's original pool, local context, and static fraction to the continuation. -/
theorem join_type_shared_integer_call (L : LocalCtx) (q : Qp) (tid : NaInvPoolName) (b k : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      lft_tok G.atomicName q static -∗ packedBox (joinHandleType joinSharedInteger) tid [b] -∗
      (∀ (returnTid : NaInvPoolName) (r : Value), NonAtomicInvariant.own returnTid ⊤ -∗ localCtx L -∗
        lft_tok G.atomicName q static -∗ packedBox joinSharedInteger returnTid [r] -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ _v, True }}) -∗
      WP (callValues joinBoxFn (Vector.singleton b) k) {{ _v, True }} := by
  let fp := fun _ : Unit => joinFunctionParams (joinSharedInteger (GF := GF)) sharedIntegerWf
  have env (κ : Lft) : ExternalCtxSat (GF := GF) [] [] ((fp ()).external κ) := by
    intro fraction
    have hincl := lft_intersect_incl_r (GF := GF) G.atomicName κ static
    have intersection : lft_intersect κ static = κ := by
      simp only [lft_intersect, static, disjUnion_empty_right]
    rw [intersection] at hincl
    change ⊢ localCtxAt fraction [] -∗ □ (externalCtx [] -∗ externalCtx [(κ, static), (κ, static)])
    iintro _ !> _
    ihave #Hincl := hincl
    have shape : externalCtx (GF := GF) [(κ, static), (κ, static)] =
        iprop(lft_incl G.atomicName κ static ∗ lft_incl G.atomicName κ static ∗ ⌜True⌝) := rfl
    isimp only [shape]
    isplitl []
    · iexact Hincl
    isplitl []
    · iexact Hincl
    · itrivial
  iintro #HLft Hpool Hlocal Hstatic Hbox Hk
  iapply fupd_wp
  ihave #HE : externalCtx ([] : ExternalCtx) $$ []
  · iunfold externalCtx
    itrivial
  ihave Htyped := join_type (joinSharedInteger (GF := GF)) sharedIntegerWf [] L
  iunfold typedInstruction at Htyped
  imod (wp_value_fupd (show Language.IntoVal joinBoxFn.toExpr joinBoxFn from ⟨rfl⟩)).mp $$
    (Htyped $$ %tid HLft HE Hpool Hlocal []) with ⟨Hpool, Hlocal, Hfn⟩
  · iunfold typeCtx
    itrivial
  icases (type_ctx_value tid joinBoxFn (joinFunctionType joinSharedInteger sharedIntegerWf).own).mp $$
    Hfn with Hfn
  have own : (joinFunctionType joinSharedInteger sharedIntegerWf).own = functionOwnership fp := rfl
  isimp only [own] at Hfn
  imodintro
  iapply type_call_iris_values [] () fp (Vector.singleton b) q tid joinBoxFn k env $$
    HLft HE Hpool Hstatic Hfn [Hbox] [Hlocal Hk]
  · have inputs : functionInputs (fp ()) (Vector.singleton b) =
        [.hasty b.toExpr (packedBox (joinHandleType joinSharedInteger))] := rfl
    isimp only [inputs]
    iapply (type_ctx_value tid b (packedBox (joinHandleType joinSharedInteger))).mpr $$ Hbox
  · iunfold callResult
    iintro %tid' %r Hpool Hstatic Hr
    have result : (fp ()).result = joinSharedInteger := rfl
    isimp only [result] at Hr
    iapply Hk $$ %tid' %r Hpool Hlocal Hstatic Hr

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
