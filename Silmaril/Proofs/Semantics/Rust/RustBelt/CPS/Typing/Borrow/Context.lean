module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
open Iris Iris.BI Iris.Std Iris.ProofMode Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem full_freeability (size : Nat) (l : Location) :
    freeableSize (GF := GF) size size l =
      match size with
      | 0 => iprop(True)
      | s + 1 => freeable l 1 (s + 1) := by
  cases size with
  | zero => rfl
  | succ s =>
    change freeable l _ (s + 1) = freeable l 1 (s + 1)
    congr 1
    apply Subtype.ext
    change (↑(s + 1) : Rat) / ↑(s + 1) = 1
    have h : (↑(s + 1) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
    grind [Rat.div_mul_cancel h]

theorem own_ptr_box (size : Nat) (own : Ownership GF) :
    ownPtrOwnership size size own = boxOwnership size own := by
  funext tid vs
  cases vs with
  | nil => rfl
  | cons v vs =>
    cases vs with
    | cons w ws =>
      cases v with
      | recursive => rfl
      | lit lit => cases lit <;> rfl
    | nil =>
      cases v with
      | recursive => rfl
      | lit lit =>
        cases lit <;> try rfl
        simp only [ownPtrOwnership, boxOwnership, full_freeability, ownedCells]
        rfl

theorem unblock_tctx_head (tid : NaInvPoolName) (p : Expr) (κ : Lft)
    (own : Ownership GF) (T : TypeCtx GF) :
    ⊢ lft_dead G.atomicName κ -∗ typeCtx tid (.blocked p κ own :: T) ={⊤}=∗
      typeCtx tid (.hasty p own :: T) := by
  simp only [typeCtx, typeCtxEntry]
  iintro Hd ⟨⟨%v, %heval, Hreturn⟩, Hrest⟩
  imod Hreturn $$ Hd with Hown
  imodintro
  iframe Hrest
  iexists v
  iframe Hown %heval

private theorem borrow_location (tid : NaInvPoolName) (p : Expr) (l : Location)
    (n size : Nat) (own : Ownership GF) (κ : Lft)
    (heval : evalPath p = some (.lit (.loc l))) :
    ⊢ lftCtx -∗ ownPtrOwnership n size own tid [.lit (.loc l)] ={⊤}=∗
      typeCtx tid [.hasty p (uniqOwnership κ own), .blocked p κ (ownPtrOwnership n size own)] := by
  unfold lftCtx
  simp only [ownPtrOwnership, typeCtx, typeCtxEntry]
  iintro Hctx ⟨Hcells, Hfree⟩
  imod bor_create G.atomicName G.intersectionName κ (ownedCells l own tid) ⊤
    CoPset.subseteq_top $$ Hctx Hcells with ⟨Hborrow, Hreturn⟩
  imodintro
  isplitl [Hborrow]
  · iexists (.lit (.loc l))
    simp only [uniqOwnership]
    iframe Hborrow %heval
  · isplitl [Hreturn Hfree]
    · iexists (.lit (.loc l))
      iframe %heval
      iintro Hd
      imod Hreturn $$ Hd with Hcells
      imodintro
      dsimp only
      iframe Hcells Hfree
    · itrivial

theorem tctx_borrow (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n size : Nat)
    (own : Ownership GF) (κ : Lft) :
    TypeCtxIncl E L [.hasty p (ownPtrOwnership n size own)]
      [.hasty p (uniqOwnership κ own), .blocked p κ (ownPtrOwnership n size own)] := by
  intro tid q
  iintro Hctx _ Hlocal Hinput
  ieval (simp only [typeCtx, typeCtxEntry]) at Hinput
  icases Hinput with ⟨⟨%v, %heval, Hown⟩, _⟩
  cases v with
  | recursive =>
    iunfold ownPtrOwnership at Hown
    iexfalso
    iexact Hown
  | lit lit =>
    cases lit with
    | loc l =>
      imod borrow_location tid p l n size own κ heval $$ Hctx Hown with Hout
      imodintro
      iframe Hlocal Hout
    | _ =>
      iunfold ownPtrOwnership at Hown
      iexfalso
      iexact Hown

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
