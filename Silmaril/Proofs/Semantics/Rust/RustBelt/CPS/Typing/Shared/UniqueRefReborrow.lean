module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared.UniqueRef
open CPS.Typing.Borrow (LocalLifetimeIncl)
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]

theorem tctx_extract_hasty_reborrow (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (target source : PackedType GF) (κ κ' : Lft) (T : TypeCtx GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ' κ) (same : eqtype E L target source) :
    TypeCtxExtractHasty E L p (packedUniqueRef κ' target).own
      (.hasty p (packedUniqueRef κ source).own :: T)
      (.blocked p κ' (packedUniqueRef κ source).own :: T) := by
  let blocked : TypeCtxEntry GF := .blocked p κ' (packedUniqueRef κ source).own
  have refl : LocalLifetimeIncl (GF := GF) E L κ' κ' := by
    intro q
    iintro _ !> _
    iapply lft_incl_refl G.atomicName κ'
  have equivalent := uniq_proper E L κ' κ' source target ⟨refl, refl⟩ ⟨same.2, same.1⟩
  have convert := tctx_extract_hasty_here E L p p (packedUniqueRef κ' source).own
    (packedUniqueRef κ' target).own (blocked :: T) rfl
    (subtype_ownership E L _ _ equivalent.1)
  have reborrow : TypeCtxIncl E L [.hasty p (packedUniqueRef κ source).own]
      [.hasty p (packedUniqueRef κ' source).own, blocked] :=
    Borrow.tctx_reborrow_uniq E L p source.own κ κ' incl
  intro tid q
  have reborrow := reborrow tid q
  have convert := convert tid q
  simp only [typeCtx] at reborrow convert ⊢
  iintro #HLft #HE HL ⟨Hparent, HT⟩
  imod reborrow $$ HLft HE HL [Hparent] with ⟨HL, Hreborrow⟩
  · iframe Hparent
  icases Hreborrow with ⟨Hchild, Hblocked, _⟩
  iapply convert $$ HLft HE HL [Hchild Hblocked HT]
  iframe Hchild Hblocked HT

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
