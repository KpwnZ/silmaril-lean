module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell
open Iris Iris.BI Iris.OFE Iris.ORA Iris.Algebra Auth Iris.Std Lifetime

open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

private theorem writer_valid (ν : Lft) : ✓ writingState ν := by
  change ✓ toAgree (DiscreteO.mk ν) ∧ True
  exact ⟨Agree.toAgree_valid, trivial⟩

theorem count_initialize : ⊢ |==> ∃ γ : GName, countAuthority (GF := GF) γ none := by
  iunfold countAuthority
  iapply iOwn_alloc (F := constOF RefCellGhost) (● (none : RefCellState))
  exact auth_valid.mpr unit_valid

theorem count_acquire (γ : GName) (ν : Lft) :
    ⊢ countAuthority (GF := GF) γ none ==∗
      countAuthority γ (writingState ν) ∗ writerFragment γ ν := by
  have update : (● (none : RefCellState)) ~~> (● writingState ν) • (◯ writingState ν) := by
    apply auth_update_alloc
    exact LocalUpdate.op_discrete (unit : RefCellState) unit (writingState ν)
      (fun _ => by rw [unit_right_id]; exact writer_valid ν)
  iunfold countAuthority, writerFragment
  iintro Hstate
  imod iOwn_update update $$ Hstate with Hboth
  imodintro
  iapply iOwn_op $$ Hboth

theorem count_release (γ : GName) (ν : Lft) :
    ⊢ countAuthority (GF := GF) γ (writingState ν) -∗ writerFragment γ ν ==∗
      countAuthority γ none := by
  have update : (● writingState ν) • (◯ writingState ν) ~~> (● (none : RefCellState)) := by
    apply auth_update_dealloc
    unfold writingState
    exact LocalUpdate.delete_option _ _
  iunfold countAuthority, writerFragment
  iintro Hstate Hwriter
  iapply iOwn_update_op update $$ [$Hstate $Hwriter]

theorem writer_matches_authority (γ : GName) (s : RefCellState) (ν : Lft) :
    ⊢ countAuthority (GF := GF) γ s -∗ writerFragment γ ν -∗ ⌜s = writingState ν⌝ := by
  iunfold countAuthority, writerFragment
  iintro Hstate Hwriter
  icases iOwn_cmraValid_op $$ [$Hstate $Hwriter] with %valid
  obtain ⟨⟨frame, eq⟩, valid⟩ := auth_both_valid_discrete.mp valid
  cases frame with
  | none =>
    ipureintro
    exact eq.trans unit_right_id
  | some frame =>
    exfalso
    have invalid : ¬✓{0} (writingState ν • some frame) := by
      unfold writingState
      exact Iris.Option.not_valid_some_exclN_op_left
    rw [eq] at valid
    exact invalid valid.validN

theorem writer_writer_excluded (γ : GName) (ν ν' : Lft) :
    ⊢ writerFragment (GF := GF) γ ν -∗ writerFragment γ ν' -∗ False := by
  iunfold writerFragment
  iintro Hleft Hright
  icases iOwn_cmraValid_op $$ [$Hleft $Hright] with %valid
  exfalso
  rw [← frag_op, frag_valid] at valid
  unfold writingState at valid
  exact Iris.Option.not_valid_some_exclN_op_left (n := 0) valid.validN

theorem writer_reader_excluded (γ : GName) (ν ν' : Lft) (q : Qp) (n : ReaderCount) :
    ⊢ writerFragment (GF := GF) γ ν -∗ readerFragment γ ν' q n -∗ False := by
  iunfold writerFragment, readerFragment
  iintro Hleft Hright
  icases iOwn_cmraValid_op $$ [$Hleft $Hright] with %valid
  exfalso
  rw [← frag_op, frag_valid] at valid
  unfold writingState at valid
  exact Iris.Option.not_valid_some_exclN_op_left (n := 0) valid.validN

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
