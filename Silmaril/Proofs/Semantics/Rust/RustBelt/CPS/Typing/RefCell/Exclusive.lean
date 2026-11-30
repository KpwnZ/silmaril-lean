module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.State

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.RefCell
open Iris Iris.BI Iris.OFE Iris.ORA Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

private theorem count_zero (s : RefCellState) (zero : stateCount s = 0) : s = none := by
  cases s with
  | none => rfl
  | some p =>
    rcases p with ⟨_, mode⟩
    cases mode with
    | inl => cases zero
    | invalid => cases zero
    | inr x =>
      rcases x with ⟨_, n⟩
      have pos := n.car.property
      change (n.car.val : Int) = 0 at zero
      omega

theorem state_count_eq_zero (s : RefCellState) : stateCount s = 0 ↔ s = none :=
  ⟨count_zero s, fun h => h ▸ rfl⟩

theorem refcell_initialize (tid : NaInvPoolName) (l : Location) (β : Lft) (ty : PackedType GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int 0)) -∗ ▷ ownedCells (l.shift 1) ty.own tid ={E}=∗
      ∃ γ : GName, naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) := by
  iintro #HLft Hcount Hcells
  iunfold lftCtx at HLft
  imod bor_create G.atomicName G.intersectionName β (ownedCells (l.shift 1) ty.own tid) E hE $$
    HLft Hcells with ⟨Hpayload, _⟩
  imod count_initialize (GF := GF) with ⟨%γ, Hauth⟩
  imod bor_create G.atomicName G.intersectionName β (refcellInvariant tid l γ β ty) E hE $$
    HLft [Hcount Hauth Hpayload] with ⟨Hinv, _⟩
  · inext
    iunfold refcellInvariant
    iexists (none : RefCellState)
    isimp only [stateCount, refcellBranch, refcellPayload]
    iframe Hcount Hauth Hpayload
  imod bor_na β tid refcellInvN (refcellInvariant tid l γ β ty) E hE $$ Hinv with Hinv
  imodintro
  iexists γ
  iexact Hinv

private theorem start_writer (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : PackedType GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ mapsto l 1 (.lit (.int (-1))) -∗ countAuthority γ none -∗
      refcellPayload β tid l ty ={E}=∗ ∃ ν, refcellInvariant tid l γ β ty ∗
        exclusiveLoan tid l γ β ν ty := by
  iintro #HLft Hcount Hauth Hpayload
  iunfold lftCtx at HLft
  imod recursive_lifetime_create G.atomicName G.intersectionName E hE $$ HLft with ⟨%a, Hν, #Hend⟩
  let ν : Lft := {a}
  imod count_acquire γ ν $$ Hauth with ⟨Hauth, Hwriter⟩
  ihave #Hincl := lft_intersect_incl_l (GF := GF) G.atomicName β ν
  iunfold refcellPayload at Hpayload
  have transition := rebor G.atomicName G.intersectionName β (lft_intersect β ν)
    (ownedCells (l.shift 1) ty.own tid) (↑lftN : CoPset) LawfulSet.subset_refl
  ihave Htransition := transition $$ HLft Hincl Hpayload
  imod fupd_mask_mono hE $$ Htransition with ⟨Hshort, Hrestore⟩
  imodintro
  iexists ν
  isplitr [Hshort Hν Hwriter]
  · iunfold refcellInvariant
    iexists (writingState ν)
    isimp only [show stateCount (writingState ν) = -1 from rfl]
    iframe Hcount Hauth
    iunfold refcellBranch, writingState
    iexists ν
    isplitl []
    · ipureintro
      rfl
    iunfold refcellRestore
    isplitr []
    · iintro Hν
      imod Hend $$ Hν with Hnext
      imodintro
      inext
      imod Hnext with Hdead
      ihave Hdead := (lft_dead_or G.atomicName β ν).mp $$ [Hdead]
      · iright
        iexact Hdead
      iunfold refcellPayload
      iapply Hrestore $$ Hdead
    · itrivial
  · iunfold exclusiveLoan, refcellPayload
    iframe Hshort Hν Hwriter

theorem wp_refcell_acquire_zero (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : PackedType GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ refcellIdle tid l γ β ty -∗
      WP (acquireCountStore l) @ E {{ v,
        ⌜v = .lit .poison⌝ ∗ ∃ ν, refcellInvariant tid l γ β ty ∗ exclusiveLoan tid l γ β ν ty }} := by
  iintro #HLft Hidle
  iunfold refcellIdle at Hidle
  icases Hidle with ⟨Hcount, Hauth, Hpayload⟩
  iunfold acquireCountStore
  iapply wp_fupd
  ihave Hwrite := wp_write_na (GF := GF) E l (.lit (.int 0))
    (show (Expr.lit (.int (-1))).toValue = some (.lit (.int (-1))) from rfl) $$ Hcount
  have age := wp_frame_step_l' (s := .NotStuck) (E₁ := E) (E₂ := E)
    (e := Expr.write .na1 (.lit (.loc l)) (.lit (.int (-1))))
    (R := iprop(countAuthority γ none ∗ refcellPayload β tid l ty))
    (Φ := fun w => iprop(⌜w = .lit .poison⌝ ∗ mapsto l 1 (.lit (.int (-1)))))
    rfl LawfulSet.subset_refl
  ihave Hlater : ▷ (countAuthority γ none ∗ refcellPayload β tid l ty) $$ [Hauth Hpayload]
  · inext
    iframe Hauth Hpayload
  ihave Haged := age $$ [$Hlater $Hwrite]
  iapply wp_wand $$ Haged
  iintro %v ⟨⟨Hauth, Hpayload⟩, %eq, Hcount⟩
  imod start_writer tid l γ β ty E hE $$ HLft Hcount Hauth Hpayload with Hwriter
  imodintro
  iframe %eq Hwriter

theorem wp_refcell_release_count_open (tid : NaInvPoolName) (l : Location) (γ : GName) (β ν : Lft)
    (ty : PackedType GF) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ ▷ refcellInvariant tid l γ β ty -∗ lft_tok G.atomicName 1 ν -∗ writerFragment γ ν -∗
      (refcellIdle tid l γ β ty -∗ WP tail {{ post }}) -∗ WP (releaseCountThen l tail) {{ post }} := by
  iintro Hinv Hν Hfrag Hnext
  iapply fupd_wp
  iunfold refcellInvariant at Hinv
  icases Hinv with ⟨%s, Hcount, Hauth, Hstate⟩
  letI : Timeless (countAuthority (GF := GF) γ s) := by unfold countAuthority; infer_instance
  imod Hauth with Hauth
  icases writer_matches_authority γ s ν $$ Hauth Hfrag with %eq
  subst s
  isimp only [show stateCount (writingState ν) = -1 from rfl] at Hcount
  have active : refcellBranch tid l β ty (writingState ν) =
      iprop(∃ ν' : Lft, ⌜toAgree (DiscreteO.mk ν) = toAgree (DiscreteO.mk ν')⌝ ∗
        refcellRestore β ν' tid l ty ∗ True) := rfl
  isimp only [active] at Hstate
  letI : Inhabited Lft := ⟨static⟩
  icases Hstate with ⟨%ν', Hsame, Hrestore, _⟩
  imod Hsame with %same
  have sameLft : ν = ν' :=
    DiscreteO.eqv_inj (toAgree.inj (OFE.Dist.of_eq (n := 0) same))
  subst ν'
  imodintro
  iunfold releaseCountThen
  let stop := Expr.letIn .anon endLifetimeExpr tail
  have stopClosed : stop.Closed [] := by
    simpa [stop, Expr.letIn, endLifetimeExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using closed
  iapply wp_spawn_let .anon _ stop stopClosed
  ihave Hwrite := wp_write_na (GF := GF) ⊤ l (.lit (.int (-1)))
    (show (Expr.lit (.int 0)).toValue = some (.lit (.int 0)) from rfl) $$ Hcount
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨_, Hcount⟩
  inext
  iunfold Expr.substBinder, stop
  iapply wp_spawn_let .anon _ tail closed
  iunfold refcellRestore at Hrestore
  ihave Hstep : (|={⊤}[∅]▷=> refcellPayload β tid l ty) $$ [Hrestore Hν]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top $$ (Hrestore $$ Hν)
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endLifetimeExpr) rfl LawfulSet.empty_subset $$
    Hstep [Hcount Hauth Hfrag Hnext]
  iapply wp_end_lifetime
  inext
  iintro Hpayload
  imod count_release γ ν $$ Hauth Hfrag with Hauth
  imodintro
  inext
  iunfold Expr.substBinder
  iapply Hnext
  iunfold refcellIdle
  iframe Hcount Hauth Hpayload

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
