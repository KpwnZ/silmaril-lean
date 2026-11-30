module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Integer
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.IntegerAccess
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)
attribute [local instance] integerShared_persistent integerOwnership_persistent

theorem shrIntOwnership_persistent (κ : Lft) (tid : NaInvPoolName) (vs : List Value) :
    Persistent (shrIntOwnership (GF := GF) κ tid vs) := by
  unfold shrIntOwnership
  split <;> infer_instance

theorem shr_int_ownership_has_size (κ : Lft) :
    OwnershipHasSize (shrIntOwnership (GF := GF) κ) 1 := by
  intro tid vs
  unfold shrIntOwnership
  split
  · iintro _
    ipureintro
    rfl
  · iintro ⟨⟩

private theorem shrLocsE_shrN (l : Location) (n : Nat) : shrLocsE l n ⊆ ↑shrN := by
  induction n generalizing l with
  | zero => exact LawfulSet.empty_subset
  | succ n ih =>
    intro i hi
    rw [shrLocsE, LawfulSet.mem_union] at hi
    rcases hi with hi | hi
    · exact nclose_subseteq shrN _ i hi
    · exact ih (l.shift 1) i hi

attribute [local instance] shrIntOwnership_persistent

theorem read_shr_int (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (shrIntOwnership κ) integerOwnership (shrIntOwnership κ) := by
  iunfold typedRead
  iintro !> %v %tid %F %qL %hF #HLft #HE Hpool HL #Href
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    have hLft : ↑lftN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_left hF
    have hRust : ↑lrustN ⊆ F := LawfulSet.subset_trans LawfulSet.union_subset_right hF
    have hShr : ↑shrN ⊆ F := nclose_subseteq' "shr" hRust
    have hAccess : ↑lftN ∪ ↑shrN ⊆ F := fun i hi =>
      (LawfulSet.mem_union.mp hi).elim (hLft i) (hShr i)
    have hPool : shrLocsE l 2 ⊆ F := LawfulSet.subset_trans (shrLocsE_shrN l 2) hShr
    imod alive F qL hLft $$ HE HL with ⟨%q, Htok, Hrecover⟩
    iunfold shrIntOwnership at Href
    imod integer_copy_shr_acc κ tid l q F F hAccess hPool $$ HLft Href Hpool Htok with
      ⟨%r, Hpool, Hloan, Hclose⟩
    iunfold integerCellsAt at Hloan
    icases Hloan with ⟨%vs, Hcells, #Hown⟩
    imod Hcells with Hcells
    imodintro
    iexists l, vs, r
    iframe Hcells Hown
    isplitl []
    · ipureintro
      rfl
    iintro Hcells
    imod Hclose $$ Hpool [Hcells] with ⟨Hpool, Htok⟩
    · inext
      iunfold integerCellsAt
      iexists vs
      iframe Hcells Hown
    imod Hrecover $$ Htok with HL
    imodintro
    iunfold shrIntOwnership
    iframe Hpool HL Href
  all_goals
    iunfold shrIntOwnership at Href
    icases Href with ⟨⟩

theorem type_deref_shr_int_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (shrIntOwnership κ)]
      (.read .na1 p) (fun v => [.hasty p (shrIntOwnership κ), .hasty v.toExpr integerOwnership]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid #HLft #HE Hpool HL ⟨Hp, _⟩
  have bind (post : Value → IProp GF) :
      WP p {{ v, WP (Expr.read .na1 v.toExpr) {{ post }} }} ⊢ WP (Expr.read .na1 p) {{ post }} :=
    wp_bind (EvContext.fill ([.read .na1] : Context))
  iapply bind
  iapply Typing.wp_hasty ⊤ tid p (shrIntOwnership κ) _ $$ Hp
  iintro %pv %eval Hp
  iapply fupd_wp
  have mask : (↑lftN ∪ ↑lrustN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one L] at HL
  ihave #Hread := read_shr_int E L κ alive
  iunfold typedRead at Hread
  imod Hread $$ %pv %tid %(⊤ : CoPset) %(1 : Qp) %mask HLft HE Hpool HL Hp with
    ⟨%l, %vs, %q, %address, Hcells, Hown, Hclose⟩
  subst pv
  iunfold integerOwnership at Hown
  imod Hown with %shape
  obtain ⟨z, rfl⟩ := shape
  iunfold mapstoVec at Hcells
  icases Hcells with ⟨Hcell, _⟩
  imodintro
  have locExpr : (Value.lit (.loc l)).toExpr = .lit (.loc l) := rfl
  isimp only [locExpr]
  iapply wp_fupd
  ihave Hwp := wp_read_na (GF := GF) ⊤ l q (.lit (.int z)) $$ [Hcell]
  · iapply later_intro $$ Hcell
  iapply wp_wand $$ Hwp
  iintro %v ⟨%eq, Hcell⟩
  subst v
  imod Hclose $$ [Hcell] with ⟨Hpool, HL, Hp⟩
  · isimp only [mapstoVec]
    iframe
  imodintro
  isimp only [local_ctx_at_one L] at HL
  iframe Hpool HL
  isplitl [Hp]
  · iapply (Typing.tctx_hasty_val' tid p (.lit (.loc l)) (shrIntOwnership κ) eval).mpr $$ Hp
  · have result := (type_ctx_value (GF := GF) tid (.lit (.int z)) integerOwnership).mpr
    simp only [typeCtx] at result
    iapply result
    iunfold integerOwnership
    ipureintro
    exact ⟨z, rfl⟩

theorem type_deref_shr_int_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrIntOwnership κ) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (shrIntOwnership κ) ::
        .hasty v.toExpr integerOwnership :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Typing.type_let E L C T rest [.hasty p (shrIntOwnership κ)]
    (fun v => [.hasty p (shrIntOwnership κ), .hasty v.toExpr integerOwnership]) x (.read .na1 p) e
    closed (type_deref_shr_int_path_instr E L κ alive p) extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
