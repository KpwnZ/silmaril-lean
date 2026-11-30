module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Packed
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem own_mono_ownership (E : ExternalCtx) (L : LocalCtx) (n : Nat)
    (source target : PackedType GF) (sub : subtype E L source target) :
    OwnershipSubtype E L (ownPtrOwnership n source.size source.own)
      (ownPtrOwnership n target.size target.own) 1 1 := by
  intro q
  iintro HL
  ihave #Hsub := subtype_ownership E L source target sub q $$ HL
  iintro !> #HE
  icases Hsub $$ HE with ⟨%sameSize, #Hown⟩
  isplitl []
  · ipureintro
    rfl
  iintro !> %tid %vs Hptr
  rcases vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  case' cons.nil =>
    cases v
    case' lit lit => cases lit
    case lit.loc l =>
      iunfold ownPtrOwnership at Hptr
      iunfold ownPtrOwnership
      icases Hptr with ⟨Hcells, Hfree⟩
      isplitr [Hfree]
      · inext
        iunfold ownedCells at Hcells
        iunfold ownedCells
        icases Hcells with ⟨%values, Hmapsto, Hvalue⟩
        iexists values
        iframe Hmapsto
        iapply Hown $$ %tid %values Hvalue
      · isimp only [← sameSize]
        iexact Hfree
  case' cons.cons =>
    cases v
    case' lit lit => cases lit
  all_goals
    iunfold ownPtrOwnership at Hptr
    iexfalso
    iexact Hptr

private theorem borrow_head (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat) (κ : Lft)
    (ty : PackedType GF) (T : TypeCtx GF) :
    TypeCtxExtractHasty E L p (uniqOwnership κ ty.own) (.hasty p (ownPtrOwnership n ty.size ty.own) :: T)
      (.blocked p κ (ownPtrOwnership n ty.size ty.own) :: T) := by
  intro tid qL
  have borrow := tctx_borrow E L p n ty.size ty.own κ tid qL
  simp only [typeCtx] at borrow ⊢
  iintro #HLft #HE HL ⟨Hptr, HT⟩
  imod borrow $$ HLft HE HL [Hptr] with ⟨HL, Hborrow⟩
  · iframe Hptr
  icases Hborrow with ⟨Hunique, Hblocked, _⟩
  imodintro
  iframe HL Hunique Hblocked HT

theorem tctx_extract_hasty_borrow (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (ty ty' : PackedType GF) (κ : Lft) (T : TypeCtx GF) (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (uniqOwnership κ ty.own)
      (.hasty p (ownPtrOwnership n ty'.size ty'.own) :: T)
      (.blocked p κ (ownPtrOwnership n ty.size ty.own) :: T) := by
  have convert := tctx_extract_hasty_here E L p p (ownPtrOwnership n ty'.size ty'.own)
    (ownPtrOwnership n ty.size ty.own) T rfl (own_mono_ownership E L n ty' ty sub)
  intro tid qL
  iintro #HLft #HE HL HT
  imod convert tid qL $$ HLft HE HL HT with ⟨HL, HT⟩
  iapply borrow_head E L p n κ ty T tid qL $$ HLft HE HL HT

theorem tctx_extract_hasty_borrow_share (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ty ty' : PackedType GF) (κ : Lft) (n : Nat) (T : TypeCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (sharedRef κ ty).own
      (.hasty p (ownPtrOwnership n ty'.size ty'.own) :: T)
      (.hasty p (sharedRef κ ty').own :: .blocked p κ (ownPtrOwnership n ty'.size ty'.own) :: T) := by
  let blocked := TypeCtxEntry.blocked p κ (ownPtrOwnership n ty'.size ty'.own)
  have share := tctx_extract_hasty_share_samelft E L p ty ty' κ (blocked :: T) alive sub
  intro tid qL
  iintro #HLft #HE HL HT
  imod borrow_head E L p n κ ty' T tid qL $$ HLft HE HL HT with ⟨HL, HT⟩
  iapply share tid qL $$ HLft HE HL HT

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
