module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderAcquire
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderRelease
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Conditional.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed
open Iris Iris.BI Iris.OFE Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

private theorem register_reader_after_store (ty : PackedType GF) (β : Lft) (tid : NaInvPoolName)
    (l : Location) (γ : GName) (s : RefCellState) (live : ¬ stateCount s ≤ -1) (q : Qp) :
    ⊢ lftCtx -∗ mapsto l 1 (.lit (.int (stateCount s + 1))) -∗ countAuthority γ s -∗
      refcellBranch tid l β ty s -∗ lft_tok G.atomicName q β ={⊤}=∗
      ∃ (ν : Lft) (p : Qp), refcellInvariant tid l γ β ty ∗
        sharedReaderLoan tid l γ β ν ty p ∗ lft_tok G.atomicName q β := by
  iintro #HLft Hcount Hauth Hbranch Htok
  cases s with
  | none =>
    isimp only [show stateCount none + 1 = 1 from rfl] at Hcount
    isimp only [refcellBranch] at Hbranch
    imod refcell_reader_start tid l γ β ty q ⊤ CoPset.subseteq_top $$
      HLft Hcount Hauth Hbranch Htok with ⟨%ν, Hinv, Hloan, Htok⟩
    imodintro
    iexists ν, (1 : Qp).half
    iframe Hinv Hloan Htok
  | some state =>
    rcases state with ⟨agree, mode⟩
    cases mode with
    | inl => exact (live (Int.le_refl _)).elim
    | invalid => exact (live (Int.le_refl _)).elim
    | inr pair =>
      rcases pair with ⟨p, n⟩
      have inspect : refcellBranch tid l β ty (some (agree, .inr (p, n))) ⊢
          ⌜∃ ν : Lft, agree = toAgree (DiscreteO.mk ν)⌝ := by
        iunfold refcellBranch
        iintro ⟨%ν, %eq, _, _⟩
        ipureintro
        exact ⟨ν, eq⟩
      have keep := (and_intro inspect .rfl).trans persistent_and_sep_mp
      icases keep $$ Hbranch with ⟨%witness, Hbranch⟩
      obtain ⟨ν, eq⟩ := witness
      subst agree
      have fixed : (some (toAgree (DiscreteO.mk ν), Csum.inr (p, n)) : RefCellState) =
          readingState ν p n := rfl
      isimp only [fixed] at Hcount Hauth Hbranch
      imod refcell_reader_add tid l γ β ν ty p n ⊤ $$ Hcount Hauth Hbranch with ⟨%r, Hinv, Hloan⟩
      imodintro
      iexists ν, r
      iframe Hinv Hloan Htok

omit [ElemG GF (constOF RefCellGhost)] in
private theorem wp_reader_test_case (z : Int) (success busy : Expr) (post : Value → IProp GF) :
    (▷ ▷ WP (if z ≤ -1 then busy else success) {{ post }}) ⊢
      WP (Expr.case (.binOp .le (.lit (.int z)) (.lit (.int (-1)))) [success, busy]) {{ post }} := by
  let test := Expr.binOp .le (.lit (.int z)) (.lit (.int (-1)))
  let tag : Int := if z ≤ -1 then 1 else 0
  have bind : WP test {{ v, WP (Expr.case v.toExpr [success, busy]) {{ post }} }} ⊢
      WP (Expr.case test [success, busy]) {{ post }} :=
    wp_bind (EvContext.fill ([.case [success, busy]] : Context))
  iintro Hnext
  iapply bind
  iapply wp_reader_integer_op .le z (-1) tag (fun _ => .le ..) (fun _ _ h => by cases h; rfl)
  inext
  by_cases busyCount : z ≤ -1
  · have selected : (if z ≤ -1 then busy else success) = busy := by simp [busyCount]
    have index : tag = 1 := by simp [tag, busyCount]
    isimp only [selected] at Hnext
    isimp only [index, Value.toExpr]
    iapply wp_case_literal (result := busy) (by decide : (0 : Int) ≤ 1) rfl post $$ Hnext
  · have selected : (if z ≤ -1 then busy else success) = success := by simp [busyCount]
    have index : tag = 0 := by simp [tag, busyCount]
    isimp only [selected] at Hnext
    isimp only [index, Value.toExpr]
    iapply wp_case_literal (result := success) (by decide : (0 : Int) ≤ 0) rfl post $$ Hnext

/-- The actual count load, writer test, and optional increment. The
continuations share their frames additively across the runtime choice. -/
theorem wp_refcell_acquire_reader_count (ty : PackedType GF) (α : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ refcellShared ty α tid l -∗ lft_tok G.atomicName q α -∗
      NonAtomicInvariant.own tid F -∗
      ((refOwnership α ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] -∗
        lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP success {{ post }}) ∧
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }})) -∗
      WP (refcellReaderDispatch (.lit (.loc l)) success busy) {{ post }} := by
  let test := Expr.case (.binOp .le (.var "n") (.lit (.int (-1)))) [
      .letIn .anon (.write .na1 (.lit (.loc l)) (.binOp .plus (.var "n") (.lit (.int 1)))) success,
      busy]
  have testClosed : test.Closed ["n"] := by
    have yes := closed_weaken _ successClosed (larger := ["n"]) (by simp)
    have no := closed_weaken _ busyClosed (larger := ["n"]) (by simp)
    simpa [test, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using And.intro yes no
  iunfold refcellShared
  iintro #HLft ⟨%β, %γ, #Hincl, #Hview⟩ Htok Hpool Harms
  iapply fupd_wp
  imod lft_incl_acc G.atomicName α β q ⊤ CoPset.subseteq_top $$ Hincl Htok with
    ⟨%p, Htok, Hreturn⟩
  have halves := (lft_tok_fractional (GF := GF) G.atomicName β).fractional p.half p.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Htok with ⟨Htok, Hreserve⟩
  imod na_bor_acc β tid refcellInvN (refcellInvariant tid l γ β ty) p.half ⊤ F
    CoPset.subseteq_top CoPset.subseteq_top hF $$ HLft Hview Htok Hpool with ⟨Hinv, Hpool, Hclose⟩
  ihave Hrejoin : (▷ refcellInvariant tid l γ β ty -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) -∗
      lft_tok G.atomicName p.half β ={⊤}=∗ lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid F)
      $$ [Hclose Hreturn]
  · iintro Hinv Hpool Hreserve
    imod Hclose $$ Hinv Hpool with ⟨Htok, Hpool⟩
    ihave Htok := halves.mpr $$ [$Htok $Hreserve]
    imod Hreturn $$ Htok with Htok
    imodintro
    iframe Htok Hpool
  iunfold refcellInvariant at Hinv
  icases Hinv with ⟨%s, Hcount, Hauth, Hbranch⟩
  let z := stateCount s
  let update := Expr.write .na1 (.lit (.loc l)) (.binOp .plus (.lit (.int z)) (.lit (.int 1)))
  let yes := Expr.letIn .anon update success
  imodintro
  iunfold refcellReaderDispatch
  iapply wp_spawn_let (.named "n") _ test testClosed
  ihave Hread := wp_read_na (GF := GF) ⊤ l 1 (.lit (.int z)) $$ Hcount
  iapply wp_wand $$ Hread
  iintro %v ⟨%eq, Hcount⟩
  subst v
  inext
  have reduced : Expr.substBinder (.named "n") (Value.lit (.int z)).toExpr test =
      Expr.case (.binOp .le (.lit (.int z)) (.lit (.int (-1)))) [yes, busy] := by
    have stable (body : Expr) (h : body.Closed []) :
        body.subst "n" (.lit (.int z)) = body :=
      subst_eq_self_of_closed _ _ _ h (by simp)
    simp [test, yes, update, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach, Value.toExpr,
      stable _ successClosed, stable _ busyClosed, Binder.names, Binder.name?, List.filterMap]
  isimp only [reduced]
  iapply wp_reader_test_case
  inext
  inext
  by_cases blocked : z ≤ -1
  · isimp only [ite_eq_left blocked]
    iapply fupd_wp
    imod Hrejoin $$ [Hcount Hauth Hbranch] Hpool Hreserve with ⟨Htok, Hpool⟩
    · inext
      iunfold refcellInvariant
      iexists s
      iframe Hcount Hauth Hbranch
    imodintro
    ihave Hno := and_elim_r $$ Harms
    iapply Hno $$ Htok Hpool
  · isimp only [ite_eq_right blocked, yes]
    iapply wp_spawn_let .anon _ success successClosed
    have add := wp_reader_count_store (GF := GF) l .plus z 1 (z + 1)
      (fun _ => .plus ..) (fun _ _ h => by cases h; rfl)
    ihave Hwrite := add $$ [Hcount]
    · iapply later_intro $$ Hcount
    iapply wp_wand $$ Hwrite
    iintro %_ Hcount
    inext
    iunfold Expr.substBinder
    iapply fupd_wp
    imod register_reader_after_store ty β tid l γ s blocked p.half $$
      HLft Hcount Hauth Hbranch Hreserve with ⟨%ν, %r, Hinv, Hloan, Hreserve⟩
    imod Hrejoin $$ [Hinv] Hpool Hreserve with ⟨Htok, Hpool⟩
    · iapply later_intro $$ Hinv
    imodintro
    ihave Hguard := ref_from_reader_loan α β ν ty tid l γ r $$ Hincl Hview Hloan
    ihave Hyes := and_elim_l $$ Harms
    iapply Hyes $$ Hguard Htok Hpool

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
