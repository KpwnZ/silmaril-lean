module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem wp_memcpy_from_shared (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (tid : NaInvPoolName) (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F)
    (p : Expr) (dst : Location) (old : List Value) (lengthEq : old.length = layout.size) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid (.hasty p (shrCopyOwnership κ layout.own)) -∗ mapstoVec dst 1 old -∗
        WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) p) @ F {{ w,
          ⌜w = .lit .poison⌝ ∗ ownedCells dst layout.own tid ∗
            NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
            typeCtxEntry tid (.hasty p (shrCopyOwnership κ layout.own)) }} := by
  iintro #HLft #HE Hpool HL Hp Hdst
  have bind (post : Value → IProp GF) :
      WP p @ F {{ v, WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) v.toExpr) @ F
        {{ post }} }} ⊢ WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) p) @ F {{ post }} :=
    wp_bind (EvContext.fill ([.appR memcpyFn [.lit (.loc dst), .lit (.int layout.size)] []] : Context))
  iapply bind
  iapply wp_hasty F tid p (shrCopyOwnership κ layout.own) _ $$ Hp
  iintro %pv %eval Hp
  iapply fupd_wp
  ihave #Hread := read_shr_copy E L κ layout alive
  iunfold typedRead at Hread
  imod Hread $$ %pv %tid %F %qL %mask HLft HE Hpool HL Hp with
    ⟨%src, %vs, %q, %address, Hcells, Hown, Hclose⟩
  subst pv
  letI := layout.own_copy tid vs
  ihave #Hown := Hown
  ihave Hsize : iprop(▷ ⌜vs.length = layout.size⌝) $$ []
  · inext
    iapply layout.own_size tid vs $$ Hown
  imod Hsize with %len
  imodintro
  have locExpr : (Value.lit (.loc src)).toExpr = .lit (.loc src) := rfl
  isimp only [locExpr]
  iapply wp_fupd
  have dstSize : (old.length : Int) = (layout.size : Int) := congrArg Int.ofNat lengthEq
  have srcSize : (vs.length : Int) = (layout.size : Int) := congrArg Int.ofNat len
  ihave Hcopy := wp_memcpy F dst src old vs q layout.size dstSize srcSize $$ [$Hdst $Hcells]
  have notVal : toVal (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) (.lit (.loc src))) =
      none := rfl
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := F) (E₂ := F)
    (R := layout.own tid vs)
    (Φ := fun w => iprop(⌜w = .lit .poison⌝ ∗ mapstoVec dst 1 vs ∗ mapstoVec src q vs))
    notVal LawfulSet.subset_refl
  ihave Haged := age $$ [$Hown $Hcopy]
  iapply wp_wand $$ Haged
  iintro %w ⟨Hown, %poison, Hdst, Hcells⟩
  imod Hclose $$ Hcells with ⟨Hpool, HL, Hp⟩
  imodintro
  iframe %poison Hpool HL
  isplitl [Hown Hdst]
  · iunfold ownedCells
    iexists vs
    iframe Hown Hdst
  · iapply (tctx_hasty_val' tid p (.lit (.loc src)) (shrCopyOwnership κ layout.own) eval).mpr $$ Hp

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
