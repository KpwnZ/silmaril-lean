module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Exclusive
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Access
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.RefCell
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

private theorem wp_refmut_store_true (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (q : Qp) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ lft_tok G.atomicName q β -∗ exclusiveLoan tid l γ β ν boolPacked -∗
      (lft_tok G.atomicName q β -∗ exclusiveLoan tid l γ β ν boolPacked -∗ WP tail {{ post }}) -∗
      WP (Expr.letIn .anon (.write .na1 (.lit (.loc (l.shift 1))) (.lit (.int 1))) tail) {{ post }} := by
  let κ := lft_intersect β ν
  let P := ownedCells (l.shift 1) (boolPacked (GF := GF)).own tid
  iintro #HLft Hβ Hloan Hnext
  iunfold lftCtx at HLft
  iunfold exclusiveLoan, refcellPayload at Hloan
  icases Hloan with ⟨Hborrow, Hν, Hfrag⟩
  icases lft_intersect_acc G.atomicName β ν q 1 $$ Hβ Hν with ⟨%r, Htok, Hsplit⟩
  iapply fupd_wp
  imod bor_acc G.atomicName G.intersectionName κ P r ⊤ CoPset.subseteq_top $$
    HLft Hborrow Htok with ⟨Hpayload, Hclose⟩
  iunfold P, ownedCells at Hpayload
  icases Hpayload with ⟨%vs, Hcells, Hown⟩
  have sized : (boolPacked (GF := GF)).own tid vs ⊢ ⌜vs.length = 1⌝ := owned_size boolPacked tid vs
  ihave Hsize := later_mono sized $$ Hown
  imod Hsize with %len
  obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  iapply wp_spawn_let .anon _ tail closed
  ihave Hwrite := wp_write_na (GF := GF) ⊤ (l.shift 1) old
    (show (Expr.lit (.int 1)).toValue = some (.lit (.int 1)) from rfl) $$ Hcell
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨_, Hcell⟩
  inext
  iunfold Expr.substBinder
  iapply fupd_wp
  imod Hclose $$ [Hcell] with ⟨Hborrow, Htok⟩
  · inext
    iunfold P, ownedCells
    iexists [.lit (.int 1)]
    have own : (boolPacked (GF := GF)).own tid [.lit (.int 1)] =
        boolOwnership tid [.lit (.int 1)] := rfl
    isimp only [own, mapstoVec]
    iframe Hcell
    iunfold boolOwnership
    ipureintro
    exact Or.inr rfl
  icases Hsplit $$ Htok with ⟨Hβ, Hν⟩
  imodintro
  iapply Hnext $$ Hβ [Hborrow Hν Hfrag]
  iunfold exclusiveLoan, refcellPayload
  iframe Hborrow Hν Hfrag

theorem wp_refcell_bool_cycle (tid : NaInvPoolName) (l : Location) (β : Lft) (q : Qp)
    (F : CoPset) (hF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ ▷ mapstoVec l 1 [.lit (.int 0), .lit (.int 0)] -∗
      lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗
      WP (refcellBoolCycle l) {{ v, ⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
        lft_tok G.atomicName q β ∗ NonAtomicInvariant.own tid F }} := by
  iintro #HLft Hcells Hβ Hpool
  iapply fupd_wp
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcount, Hvalue⟩
  imod refcell_initialize tid l β boolPacked ⊤ CoPset.subseteq_top $$ HLft Hcount [Hvalue] with ⟨%γ, #Hview⟩
  · inext
    iunfold ownedCells
    iexists [.lit (.int 0)]
    have own : (boolPacked (GF := GF)).own tid [.lit (.int 0)] =
        boolOwnership tid [.lit (.int 0)] := rfl
    isimp only [own]
    iframe Hvalue
    iunfold boolOwnership
    ipureintro
    exact Or.inl rfl
  imodintro
  let ok := Expr.lit (.int 1)
  let success := Expr.letIn .anon (.write .na1 (.lit (.loc (l.shift 1))) ok) (releaseCountThen l ok)
  let busy := Expr.lit (.int 0)
  let post : Value → IProp GF := fun v => iprop(⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
    lft_tok G.atomicName q β ∗ NonAtomicInvariant.own tid F)
  iunfold refcellBoolCycle
  iapply wp_refcell_acquire_count tid l γ β boolPacked q F hF success busy rfl rfl post $$
    HLft Hview Hβ Hpool [] []
  · iintro %ν Hguard Hβ Hpool
    iunfold success
    iapply wp_refmut_store_true tid l γ β ν q (releaseCountThen l ok) rfl post $$
      HLft Hβ Hguard [Hpool]
    iintro Hβ Hguard
    ihave #Hrefl := lft_incl_refl (GF := GF) G.atomicName β
    ihave Hguard := refmut_from_exclusive_loan β β ν tid l γ boolPacked $$ Hrefl Hview Hguard
    iapply wp_refmut_release_count β boolPacked tid (l.shift 1) l q F hF ok rfl post $$
      HLft Hβ Hpool Hguard []
    iintro Hβ Hpool
    iapply wp_value (show Language.IntoVal ok (.lit (.int 1)) from ⟨rfl⟩)
    iunfold post
    iframe Hβ Hpool
    ipureintro
    exact Or.inr rfl
  · iintro Hβ Hpool
    iapply wp_value (show Language.IntoVal busy (.lit (.int 0)) from ⟨rfl⟩)
    iunfold post
    iframe Hβ Hpool
    ipureintro
    exact Or.inl rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
