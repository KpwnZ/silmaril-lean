module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private def pairValues : List Value := [.lit (.int 17), .lit (.int (-9))]

private def pairOwnership : Ownership GF :=
  fun _ vs => iprop(⌜vs = pairValues⌝)

omit [TypeG GF] in
private theorem pair_size : OwnershipHasSize (pairOwnership (GF := GF)) 2 := by
  intro tid vs
  iunfold pairOwnership
  iintro %h
  subst vs
  ipureintro
  rfl

private def pairLayout : FracturedCopyLayout GF :=
  ⟨2, pairOwnership, pair_size, fun _ _ => by unfold pairOwnership; infer_instance⟩

private def offsetPath (base : Location) : Expr :=
  .binOp .offset (.lit (.loc base)) (.lit (.int 3))

-- The expression returns poison as in the source. The two distinct values
-- are returned as destination cells after the entire source loan closes.
private theorem shared_memcpy_two_cells (κ parent : Lft) (tid : NaInvPoolName)
    (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F) (dst base : Location) :
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    let p := offsetPath base
    let ref := TypeCtxEntry.hasty p (shrCopyOwnership κ pairOwnership)
    (⊢ lftCtx -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid ref -∗ mapstoVec dst 1 [.lit .poison, .lit .poison] -∗
        WP (memcpyExpr (.lit (.loc dst)) (.lit (.int 2)) p) @ F {{ v,
          ⌜v = .lit .poison⌝ ∗ mapstoVec dst 1 [.lit (.int 17), .lit (.int (-9))] ∗
            NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗ typeCtxEntry tid ref }}) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let p := offsetPath base
  let layout := pairLayout (GF := GF)
  let ref := TypeCtxEntry.hasty p (shrCopyOwnership κ layout.own)
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  change ⊢ lftCtx -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
    typeCtxEntry tid ref -∗ mapstoVec dst 1 [.lit .poison, .lit .poison] -∗
      WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) p) @ F {{ v,
        ⌜v = .lit .poison⌝ ∗ mapstoVec dst 1 [.lit (.int 17), .lit (.int (-9))] ∗
          NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗ typeCtxEntry tid ref }}
  iintro #HLft Hpool HL Href Hdst
  ihave #HE : externalCtx (GF := GF) [] $$ []
  · iunfold externalCtx
    itrivial
  ihave Hcopy := wp_memcpy_from_shared [] L κ layout alive tid qL F mask
    p dst [.lit .poison, .lit .poison] rfl $$ HLft HE Hpool HL Href Hdst
  iapply wp_wand $$ Hcopy
  iintro %v ⟨%poison, Hdst, Hpool, HL, Href⟩
  iunfold ownedCells at Hdst
  icases Hdst with ⟨%vs, Hdst, Hown⟩
  isimp only [layout, pairLayout] at Hown
  iunfold pairOwnership at Hown
  icases Hown with %eq
  subst vs
  isimp only [pairValues] at Hdst
  iframe %poison Hdst Hpool HL Href

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
