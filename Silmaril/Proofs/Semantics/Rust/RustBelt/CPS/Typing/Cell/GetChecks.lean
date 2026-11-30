module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Get.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

def emptyLayout : FracturedCopyLayout GF :=
  ⟨0, uninitOwnership 0, fun _ _ => .rfl, fun _ _ => by unfold uninitOwnership; infer_instance⟩

noncomputable def emptyTy : PackedType GF :=
  packPointee (copyLayoutSharing emptyLayout) 0 emptyLayout.own_size

private theorem empty_copy : PackedCopy (emptyTy (GF := GF)) := packed_copy_of_layout emptyLayout

def pairValues : List Value := [.lit (.int 17), .lit (.int (-9))]

def pairOwnership : Ownership GF := fun _ vs => iprop(⌜vs = pairValues⌝)

def pairLayout : FracturedCopyLayout GF :=
  ⟨2, pairOwnership, by
    intro tid vs
    iunfold pairOwnership
    iintro %shape
    subst vs
    ipureintro
    rfl, by intro tid vs; unfold pairOwnership; infer_instance⟩

noncomputable def pairTy : PackedType GF :=
  packPointee (copyLayoutSharing pairLayout) 2 pairLayout.own_size

private theorem pair_copy : PackedCopy (pairTy (GF := GF)) := packed_copy_of_layout pairLayout

example : TypedVal (GF := GF) (cellGet 0) (cellGetType emptyTy ⟨[], []⟩).own :=
  cell_get_type emptyTy ⟨[], []⟩ empty_copy

example : TypedVal (GF := GF) (cellGet 2) (cellGetType pairTy ⟨[], []⟩).own :=
  cell_get_type pairTy ⟨[], []⟩ pair_copy

theorem get_empty (α : Lft) (tid : NaInvPoolName) (c ptr : Location) (k : Value)
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      ▷ mapstoVec c 1 [.lit (.loc ptr)] -∗ ▷ freeable c 1 1 -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox emptyTy tid [r] -∗
        (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells ptr (emptyTy (GF := GF)).own tid) -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (cellGet 0).toExpr [k.toExpr, .lit (.loc c)]) {{ post }} := by
  iintro #HLft Hpool HL Href Hfree Hk
  have run := wp_cell_get_registered emptyTy empty_copy α tid c ptr k post
  have size : (emptyTy (GF := GF)).size = 0 := rfl
  simp only [size] at run
  iapply run $$ HLft Hpool HL [] Href Hfree Hk
  inext
  iunfold ownedCells
  iexists []
  have own : (emptyTy (GF := GF)).own tid [] = uninitOwnership 0 tid [] := rfl
  isimp only [own, mapstoVec, uninitOwnership]
  itrivial

theorem get_two_cells (α : Lft) (tid : NaInvPoolName) (c ptr : Location) (k : Value)
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      ▷ mapstoVec ptr 1 [.lit (.int 17), .lit (.int (-9))] -∗
      ▷ mapstoVec c 1 [.lit (.loc ptr)] -∗ ▷ freeable c 1 1 -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox pairTy tid [r] -∗
        (lft_dead G.atomicName α ={⊤}=∗ ▷ ownedCells ptr (pairTy (GF := GF)).own tid) -∗
        WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app (cellGet 2).toExpr [k.toExpr, .lit (.loc c)]) {{ post }} := by
  iintro #HLft Hpool HL Hcells Href Hfree Hk
  have run := wp_cell_get_registered pairTy pair_copy α tid c ptr k post
  have size : (pairTy (GF := GF)).size = 2 := rfl
  simp only [size] at run
  iapply run $$ HLft Hpool HL [Hcells] Href Hfree Hk
  inext
  iunfold ownedCells
  iexists [.lit (.int 17), .lit (.int (-9))]
  iframe Hcells
  have own : (pairTy (GF := GF)).own tid [.lit (.int 17), .lit (.int (-9))] =
      pairOwnership tid [.lit (.int 17), .lit (.int (-9))] := rfl
  isimp only [own, pairOwnership]
  ipureintro
  rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell
