module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell
open Iris Iris.BI Iris.OFE Iris.ORA Iris.Algebra Auth Iris.Std Lifetime
open scoped PosCommMonoidLike

local instance : LeftCancelAdd ReaderCount where
  cancel_left h := by
    exact congrArg DiscreteO.mk (Subtype.ext
      (Nat.add_left_cancel (congrArg (fun n : ReaderCount => n.car.val) h)))

private theorem reading_cancel (ν : Lft) (q : Qp) (n : ReaderCount) :
    Cancelable (readingState ν q n) := by
  unfold readingState
  infer_instance

private theorem reading_op (ν : Lft) (q r : Qp) (n m : ReaderCount) :
    readingState ν q n • readingState ν r m = readingState ν (q + r) (n + m) := by
  change some (toAgree (DiscreteO.mk ν) • toAgree (DiscreteO.mk ν), Csum.inr (q + r, n + m)) =
    readingState ν (q + r) (n + m)
  rw [Agree.op_def, Agree.op_idemp]
  rfl

private theorem reader_valid (ν : Lft) (q : Qp) (n : ReaderCount) (valid : ✓ q) :
    ✓ readingState ν q n := by
  change ✓ toAgree (DiscreteO.mk ν) ∧ (✓ q ∧ True)
  exact ⟨Agree.toAgree_valid, valid, trivial⟩

variable {GF : BundledGFunctors} [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

theorem count_reader_start (γ : GName) (ν : Lft) (q : Qp) (valid : ✓ q) :
    ⊢ countAuthority (GF := GF) γ none ==∗
      countAuthority γ (readingState ν q oneReader) ∗ readerFragment γ ν q oneReader := by
  let new := readingState ν q oneReader
  have update : (● (none : RefCellState)) ~~> (● new) • (◯ new) := by
    apply auth_update_alloc
    exact LocalUpdate.op_discrete (unit : RefCellState) unit new
      (fun _ => by rw [unit_right_id]; exact reader_valid ν q oneReader valid)
  iunfold countAuthority, readerFragment
  iintro Hstate
  imod iOwn_update update $$ Hstate with Hboth
  imodintro
  iapply iOwn_op $$ Hboth

theorem count_reader_add (γ : GName) (ν : Lft) (q r : Qp) (n : ReaderCount) (valid : ✓ (q + r)) :
    ⊢ countAuthority (GF := GF) γ (readingState ν q n) ==∗
      countAuthority γ (readingState ν (q + r) (n + oneReader)) ∗ readerFragment γ ν r oneReader := by
  let old := readingState ν q n
  let new := readingState ν r oneReader
  have added : new • old = readingState ν (q + r) (n + oneReader) :=
    (comm : new • old = old • new).trans (reading_op ν q r n oneReader)
  have good : ✓ new • old := by rw [added]; exact reader_valid ν (q + r) (n + oneReader) valid
  have update : (● old) ~~> (● (new • old)) • (◯ new) := by
    apply auth_update_alloc
    exact LocalUpdate.op_discrete old unit new (fun _ => good)
  iunfold countAuthority, readerFragment
  iintro Hstate
  imod iOwn_update update $$ Hstate with Hboth
  imodintro
  isimp only [← added]
  iapply iOwn_op $$ Hboth

theorem reader_matches_authority (γ : GName) (s : RefCellState) (ν : Lft) (q : Qp) :
    ⊢ countAuthority (GF := GF) γ s -∗ readerFragment γ ν q oneReader -∗
      ⌜s = readingState ν q oneReader ∨
        ∃ r n, s = readingState ν (q + r) (oneReader + n)⌝ := by
  iunfold countAuthority, readerFragment
  iintro Hstate Hreader
  icases iOwn_cmraValid_op $$ [$Hstate $Hreader] with %valid
  obtain ⟨⟨frame, eq⟩, hv⟩ := auth_both_valid_discrete.mp valid
  ipureintro
  cases frame with
  | none => exact Or.inl (eq.trans unit_right_id)
  | some frame =>
    rcases frame with ⟨agree, mode⟩
    rw [eq] at hv
    cases mode with
    | inl x => exact False.elim (show False from hv.2)
    | invalid => exact False.elim (show False from hv.2)
    | inr pair =>
      rcases pair with ⟨r, n⟩
      have a : toAgree (DiscreteO.mk ν) = agree := Agree.op_inv hv.1
      subst agree
      exact Or.inr ⟨r, n, eq.trans (reading_op ν q r oneReader n)⟩

theorem count_reader_release_last (γ : GName) (ν : Lft) (q : Qp) :
    ⊢ countAuthority (GF := GF) γ (readingState ν q oneReader) -∗
      readerFragment γ ν q oneReader ==∗ countAuthority γ none := by
  let own := readingState ν q oneReader
  letI : Cancelable own := reading_cancel ν q oneReader
  have update : (● own) • (◯ own) ~~> (● (none : RefCellState)) := by
    apply auth_update_dealloc
    exact LocalUpdate.delete_option_cancelable own
  iunfold countAuthority, readerFragment
  iintro Hstate Hreader
  iapply iOwn_update_op update $$ [$Hstate $Hreader]

theorem count_reader_release_more (γ : GName) (ν : Lft) (q r : Qp) (n : ReaderCount) :
    ⊢ countAuthority (GF := GF) γ (readingState ν (q + r) (oneReader + n)) -∗
      readerFragment γ ν q oneReader ==∗ countAuthority γ (readingState ν r n) := by
  let own := readingState ν q oneReader
  let rest := readingState ν r n
  letI : Cancelable own := reading_cancel ν q oneReader
  have update : (● (own • rest)) • (◯ own) ~~> (● rest) :=
    auth_update_dealloc (cancel_local_update_unit own rest)
  iunfold countAuthority, readerFragment
  iintro Hstate Hreader
  isimp only [← reading_op ν q r oneReader n] at Hstate
  iapply iOwn_update_op update $$ [$Hstate $Hreader]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
