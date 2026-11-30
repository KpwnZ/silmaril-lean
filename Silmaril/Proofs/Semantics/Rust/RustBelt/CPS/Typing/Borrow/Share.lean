module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Packed
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem share_head (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (ty : PackedType GF) (T : TypeCtx GF) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    TypeCtxIncl E L (.hasty p (uniqOwnership κ ty.own) :: T)
      (.hasty p (sharedRef κ ty).own :: T) := by
  intro tid qL
  simp only [typeCtx, typeCtxEntry]
  iintro #HLft #HE HL ⟨⟨%v, %eval, Huniq⟩, Hframe⟩
  imod alive ⊤ qL CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, Hclose⟩
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    iunfold uniqOwnership at Huniq
    imod share ty κ tid l q ⊤ CoPset.subseteq_top $$ HLft Huniq Htok with ⟨Hshared, Htok⟩
    imod Hclose $$ Htok with HL
    imodintro
    iframe HL Hframe
    iexists (.lit (.loc l))
    have own : (sharedRef κ ty).own tid [.lit (.loc l)] = ty.shared κ tid l := rfl
    isimp only [own]
    iframe Hshared %eval
  all_goals
    iunfold uniqOwnership at Huniq
    iexfalso
    iexact Huniq

theorem tctx_share (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    TypeCtxIncl E L [.hasty p (uniqOwnership κ ty.own)] [.hasty p (sharedRef κ ty).own] :=
  share_head E L p κ ty [] alive

theorem tctx_extract_hasty_share_samelft (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ty ty' : PackedType GF) (κ : Lft) (T : TypeCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (sharedRef κ ty).own
      (.hasty p (uniqOwnership κ ty'.own) :: T) (.hasty p (sharedRef κ ty').own :: T) := by
  have refl : LocalLifetimeIncl (GF := GF) E L κ κ := by
    intro q
    iintro _ !> _
    iapply lft_incl_refl G.atomicName κ
  have sharedSub := subtype_ownership E L (sharedRef κ ty') (sharedRef κ ty)
    (shr_mono E L κ κ ty' ty refl sub)
  have copy : OwnershipCopy (sharedRef κ ty').own := by
    intro tid vs
    change Persistent (Shared.shrOwnership (ty'.shared κ) tid vs)
    unfold Shared.shrOwnership
    split <;> infer_instance
  have extract := tctx_extract_hasty_here_copy_subtype E L p p (sharedRef κ ty').own
    (sharedRef κ ty).own T rfl copy sharedSub
  intro tid q
  iintro #HLft #HE HL Huniq
  imod share_head E L p κ ty' T alive tid q $$ HLft HE HL Huniq with ⟨HL, Hshared⟩
  iapply extract tid q $$ HLft HE HL Hshared

theorem tctx_extract_hasty_share (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ty ty' : PackedType GF) (κ κ' : Lft) (T : TypeCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (incl : LocalLifetimeIncl (GF := GF) E L κ κ') (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (sharedRef κ ty).own
      (.hasty p (uniqOwnership κ' ty'.own) :: T)
      (.hasty p (sharedRef κ ty').own :: .blocked p κ (uniqOwnership κ' ty'.own) :: T) := by
  let blocked := TypeCtxEntry.blocked p κ (uniqOwnership κ' ty'.own)
  have extract := tctx_extract_hasty_share_samelft E L p ty ty' κ (blocked :: T) alive sub
  intro tid q
  have shareShort := extract tid q
  have reborrow := tctx_reborrow_uniq E L p ty'.own κ' κ incl tid q
  simp only [typeCtx] at shareShort reborrow ⊢
  iintro #HLft #HE HL ⟨Huniq, Hframe⟩
  imod reborrow $$ HLft HE HL [Huniq] with ⟨HL, Hshort⟩
  · iframe Huniq
  icases Hshort with ⟨Hshort, Hblocked, _⟩
  iapply shareShort $$ HLft HE HL [Hshort Hblocked Hframe]
  iframe Hshort Hblocked Hframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
