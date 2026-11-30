module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Iris.ProgramLogic Lifetime Shared
open Borrow (LocalLifetimeIncl)
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

example : COFE (PackedType GF) := inferInstance

private def refinedOwnership (accepts : Int → Prop) : Ownership GF :=
  fun _ vs => iprop(⌜∃ z : Int, vs = [.lit (.int z)] ∧ accepts z⌝)

private def refinedLayout (accepts : Int → Prop) : FracturedCopyLayout GF where
  size := 1
  own := refinedOwnership accepts
  own_size := by
    intro tid vs
    unfold refinedOwnership
    iintro %shape
    obtain ⟨_, rfl, _⟩ := shape
    ipureintro
    rfl
  own_copy := by
    intro tid vs
    unfold refinedOwnership
    infer_instance

private noncomputable def refinedType (accepts : Int → Prop) : PackedType GF :=
  packPointee (copyLayoutSharing (refinedLayout accepts)) 1 (refinedLayout accepts).own_size

private theorem refined_subtype (E : ExternalCtx) (L : LocalCtx) (p q : Int → Prop)
    (h : ∀ z, p z → q z) : subtype E L (refinedType (GF := GF) p) (refinedType q) := by
  intro fraction
  iintro _ !> _
  have incl :
      type_incl (refinedType (GF := GF) p) (refinedType q) =
        iprop(⌜(1 : Nat) = 1⌝ ∗
          (□ ∀ (tid : NaInvPoolName) (vs : List Value),
            refinedOwnership p tid vs -∗ refinedOwnership q tid vs) ∗
          (□ ∀ (κ : Lft) (tid : NaInvPoolName) (l : Location),
            fracturedShared (refinedOwnership p) κ tid l -∗ fracturedShared (refinedOwnership q) κ tid l)) :=
    rfl
  rw [incl]
  isplitl []
  · ipureintro
    trivial
  ihave #Hown : □ ∀ (tid : NaInvPoolName) (vs : List Value),
      refinedOwnership p tid vs -∗ refinedOwnership q tid vs $$ []
  · iintro !> %tid %vs
    iunfold refinedOwnership
    iintro %shape
    obtain ⟨z, hv, hp⟩ := shape
    ipureintro
    exact ⟨z, hv, h z hp⟩
  iframe Hown
  iintro !> %κ %tid %l
  iunfold fracturedShared
  iintro ⟨%vs, Hcells, HP⟩
  iexists vs
  iframe Hcells
  inext
  iapply Hown $$ %tid %vs HP

/-- Widen a literal through the nonnegative integer type, shorten a static
shared reference, and read it with the real local lifetime loan. -/
theorem packed_shared_integer_read (κ : Lft) (p : Expr) (n : Int) (nonnegative : 0 ≤ n) :
    ⊢ typedInstruction [] [(κ, [])]
      [.hasty p (sharedRef static (refinedType (fun z => z = n))).own] (.read .na1 p)
      (fun v => [.hasty p (shrCopyOwnership κ (refinedOwnership (fun _ => True))),
        .hasty v.toExpr (refinedOwnership (fun _ => True))]) := by
  let L : LocalCtx := [(κ, [])]
  let a := refinedType (GF := GF) (fun z => z = n)
  let b := refinedType (GF := GF) (fun z => 0 ≤ z)
  let c := refinedType (GF := GF) (fun _ => True)
  have hab : subtype [] L a b :=
    refined_subtype [] L _ _ (fun _ hz => hz.symm ▸ nonnegative)
  have hbc : subtype [] L b c := refined_subtype [] L _ _ (fun _ _ => trivial)
  have hac := subtype_trans [] L a b c hab hbc
  have shorten : LocalLifetimeIncl (GF := GF) [] L κ static := by
    intro fraction
    iintro _ !> _
    have h := lft_intersect_incl_r (GF := GF) G.atomicName κ static
    have intersection : lft_intersect κ static = κ := by
      simp only [lft_intersect, static, disjUnion_empty_right]
    rw [intersection] at h
    iapply h
  have sub := shr_mono [] L static κ a c shorten hac
  have subOwn := subtype_ownership [] L (sharedRef static a) (sharedRef κ c) sub
  have targetOwn : (sharedRef κ c).own = shrCopyOwnership κ (refinedOwnership (fun _ => True)) := rfl
  rw [targetOwn] at subOwn
  have coerce := subtype_tctx_incl [] L p (sharedRef static a).own
    (shrCopyOwnership κ (refinedOwnership (fun _ => True))) subOwn
  have alive : LocalLifetimeAlive (GF := GF) [] L κ :=
    lctx_lft_alive_local [] L κ [] (by simp [L]) (by simp)
  iunfold typedInstruction
  iintro %tid #HLft #HE Hpool HL Hinput
  iapply fupd_wp
  isimp only [← local_ctx_at_one ([(κ, [])] : LocalCtx)] at HL
  imod coerce tid 1 $$ HLft HE HL Hinput with ⟨HL, Hown⟩
  isimp only [local_ctx_at_one L] at HL
  imodintro
  ihave Hread := type_deref_shr_copy_path_instr [] L κ (refinedLayout (fun _ => True)) rfl alive p
  iunfold typedInstruction at Hread
  have layoutOwn : (refinedLayout (GF := GF) (fun _ => True)).own =
      refinedOwnership (fun _ => True) := rfl
  isimp only [layoutOwn] at Hread
  iapply Hread $$ %tid HLft HE Hpool HL Hown

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
