module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
open Iris Iris.BI Iris.Std Iris.ProofMode Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem tctx_reborrow_uniq (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (κ κ' : Lft) (incl : LocalLifetimeIncl (GF := GF) E L κ' κ) :
    TypeCtxIncl E L [.hasty p (uniqOwnership κ own)]
      [.hasty p (uniqOwnership κ' own), .blocked p κ' (uniqOwnership κ own)] := by
  intro tid q
  iintro #Hctx #HE HL Hinput
  have hlocal := (and_intro (P := localCtxAt (GF := GF) q L) .rfl (incl q)).trans
    persistent_and_sep_mp
  icases hlocal $$ HL with ⟨HL, #Hderive⟩
  ihave #Hincl := Hderive $$ HE
  ieval (simp only [typeCtx, typeCtxEntry]) at Hinput
  icases Hinput with ⟨⟨%v, %heval, Hown⟩, _⟩
  cases v with
  | recursive =>
    iunfold uniqOwnership at Hown
    iexfalso
    iexact Hown
  | lit lit =>
    cases lit with
    | loc l =>
      iunfold uniqOwnership at Hown
      iunfold lftCtx at Hctx
      imod rebor G.atomicName G.intersectionName κ κ' (ownedCells l own tid) ⊤
        CoPset.subseteq_top $$ Hctx Hincl Hown with ⟨Hshort, Hreturn⟩
      imodintro
      iframe HL
      simp only [typeCtx, typeCtxEntry]
      isplitl [Hshort]
      · iexists (.lit (.loc l))
        simp only [uniqOwnership]
        iframe Hshort %heval
      · isplitl [Hreturn]
        · iexists (.lit (.loc l))
          simp only [uniqOwnership]
          iframe Hreturn %heval
        · itrivial
    | _ =>
      iunfold uniqOwnership at Hown
      iexfalso
      iexact Hown

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
