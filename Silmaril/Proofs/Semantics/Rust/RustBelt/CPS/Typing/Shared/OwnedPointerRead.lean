module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.OwnedPointer
open Iris Iris.Std Iris.BI Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem type_deref_shr_own_instr (ty : PackedType GF) (E : ExternalCtx) (L : LocalCtx)
    (κ : Lft) (p : Expr) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedInstruction E L [.hasty p (shrOwnership (ownPtrShared ty κ))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (shrOwnership (ty.shared κ))]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  have bindRead (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢
        WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iapply bindRead
  iapply Typing.wp_hasty ⊤ tid p (shrOwnership (ownPtrShared ty κ)) _ $$ Hp
  iintro %pv _ Hp
  cases pv
  case' lit lit => cases lit
  case lit.loc l =>
    iapply fupd_wp
    isimp only [← local_ctx_at_one L] at HL
    have hLft : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    have hFull : (↑shrN ∪ ↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
    imod alive ⊤ 1 hLft $$ HE HL with ⟨%q, Htok, Hreturn⟩
    have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
    rw [Qp.half_add_half] at halves
    icases halves.mp $$ Htok with ⟨HtokCell, HtokShare⟩
    isimp only [shrOwnership] at Hp
    iunfold ownPtrShared at Hp
    icases Hp with ⟨%inner, Hfrac, Hdelayed⟩
    let value : Value := .lit (.loc inner)
    letI : Fractional (fun r => mapstoVec (GF := GF) l r [value]) := mapstoVec_fractional l [value]
    imod frac_bor_acc κ (fun r => mapstoVec l r [value]) q.half ⊤ hLft $$
      HLft Hfrac HtokCell with ⟨%r, Hcell, HcloseCell⟩
    let reduced : CoPset := ⊤ \ ↑shrN
    iunfold delayedSharing at Hdelayed
    ihave Hstep := Hdelayed $$ %(⊤ : CoPset) %q.half %hFull HtokShare
    have shared : ty.toPointee.shared = ty.shared := rfl
    isimp only [shared] at Hstep
    ihave Hcell' : ▷ mapsto l r value $$ [Hcell]
    · inext
      isimp only [mapstoVec] at Hcell
      icases Hcell with ⟨Hcell, _⟩
      iexact Hcell
    imodintro
    have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
    isimp only [locExpr]
    iapply wp_fupd
    ihave Hwp := wp_read_na (GF := GF) reduced l r value $$ Hcell'
    have notVal : toVal (Expr.read .na1 (.lit (.loc l))) = none := rfl
    have step := wp_frame_step_l (s := .NotStuck) (E₁ := ⊤) (E₂ := reduced)
      (R := iprop(ty.shared κ tid inner ∗ lft_tok G.atomicName q.half κ))
      (Φ := fun w => iprop(⌜w = value⌝ ∗ mapsto l r value)) notVal CoPset.subseteq_top
    ihave Hread := step $$ [$Hstep $Hwp]
    iapply wp_wand $$ Hread
    iintro %v ⟨⟨Hshared, HtokShare⟩, %eq, Hcell⟩
    subst v
    imod HcloseCell $$ [Hcell] with HtokCell
    · iapply later_intro
      isimp only [mapstoVec]
      iframe Hcell
    ihave Htok := halves.mpr $$ [$HtokCell $HtokShare]
    imod Hreturn $$ Htok with HL
    imodintro
    isimp only [local_ctx_at_one L] at HL
    iframe Hpool HL
    have result := (type_ctx_value (GF := GF) tid value (shrOwnership (ty.shared κ))).mpr
    simp only [typeCtx] at result
    iapply result
    isimp only [value, shrOwnership]
    iexact Hshared
  all_goals
    iunfold shrOwnership at Hp
    icases Hp with ⟨⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
