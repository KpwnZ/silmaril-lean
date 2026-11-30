module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.Std Iris.BI Iris.ProgramLogic Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private def literalOwnership (n : Int) : Ownership GF :=
  fun _ vs => iprop(⌜vs = [.lit (.int n)]⌝)

private def literalLayout (n : Int) : FracturedCopyLayout GF where
  size := 1
  own := literalOwnership n
  own_size := by
    intro tid vs
    unfold literalOwnership
    iintro %shape
    subst vs
    ipureintro
    rfl
  own_copy := by
    intro tid vs
    unfold literalOwnership
    infer_instance

private def intLayout : FracturedCopyLayout GF :=
  ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩

private theorem literal_pointee_subtype (E : ExternalCtx) (L : LocalCtx) (n : Int) :
    PointeeSubtype E L (copyLayoutSharing (literalLayout (GF := GF) n)) (copyLayoutSharing intLayout) 1 1 := by
  intro q
  iintro _ !> _
  isimp only [pointeeTypeIncl, copyLayoutSharing, literalLayout, intLayout]
  isplitl []
  · ipureintro
    trivial
  ihave #Hown : □ ∀ (tid : NaInvPoolName) (vs : List Value),
      literalOwnership n tid vs -∗ integerOwnership tid vs $$ []
  · iintro !> %tid %vs
    iunfold literalOwnership, integerOwnership
    iintro %shape
    ipureintro
    exact ⟨n, shape⟩
  iframe Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%vs, Hcells, HownLiteral⟩
  iexists vs
  iframe Hcells
  inext
  iapply Hown $$ %tid %vs HownLiteral

/-- Coerce a static reference to a fixed integer into a shared reference to
any integer at the local lifetime, then perform the checked non-atomic load. -/
theorem type_deref_after_shared_subtype (κ : Lft) (p : Expr) (n : Int) :
    ⊢ typedInstruction [] [(κ, [])]
      [.hasty p (sharedReference static (copyLayoutSharing (literalLayout n))).own]
      (.read .na1 p) (fun v => [.hasty p (shrIntOwnership κ), .hasty v.toExpr integerOwnership]) := by
  let L : LocalCtx := [(κ, [])]
  let source := copyLayoutSharing (literalLayout (GF := GF) n)
  let target := copyLayoutSharing (intLayout (GF := GF))
  have alive : LocalLifetimeAlive (GF := GF) [] L κ :=
    lctx_lft_alive_local [] L κ [] (by simp [L]) (by simp)
  have incl : LocalLifetimeIncl (GF := GF) [] L κ static := by
    intro q
    iintro _ !> _
    have h := lft_intersect_incl_r (GF := GF) G.atomicName κ static
    have intersection : lft_intersect κ static = κ := by
      simp only [lft_intersect, static, disjUnion_empty_right]
    rw [intersection] at h
    iapply h
  have sub := shr_mono [] L static κ source target 1 1 incl (literal_pointee_subtype [] L n)
  have subOwn := pointee_subtype_ownership [] L (sharedReference static source)
    (sharedReference κ target) 1 1 sub
  have targetOwn : (sharedReference κ target).own = shrIntOwnership κ := rfl
  rw [targetOwn] at subOwn
  have coerce := subtype_tctx_incl [] L p (sharedReference static source).own (shrIntOwnership κ) subOwn
  iunfold typedInstruction
  iintro %tid #HLft #HE Hpool HL Hown
  iapply fupd_wp
  isimp only [← local_ctx_at_one ([(κ, [])] : LocalCtx)] at HL
  imod coerce tid 1 $$ HLft HE HL Hown with ⟨HL, Hown⟩
  isimp only [local_ctx_at_one L] at HL
  imodintro
  ihave Hread := type_deref_shr_int_path_instr [] L κ alive p
  iunfold typedInstruction at Hread
  iapply Hread $$ %tid HLft HE Hpool HL Hown

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
