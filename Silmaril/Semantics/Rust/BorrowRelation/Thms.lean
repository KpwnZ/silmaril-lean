module

public import Silmaril.Semantics.Rust.BorrowRelation.Defs
import Silmaril.Proofs.Semantics.Rust.BorrowRelation.Trace

public section

namespace Silmaril.Semantics.Rust.BorrowRelation

/-- For every finite trace of unprotected mutable retags and writes through the newest
tag, both one-location runs succeed, their per-event observations agree after tag
projection, and the final integer is the unsigned value of the final byte. -/
theorem nested_agreement (initial : UInt8) (events : List Event) :
    ∃ stackedFinal treeFinal stackedObs treeObs,
      StackedBorrows.run (StackedBorrows.State.initial (Int.ofNat initial.toNat))
          (stackedActions 0 events) = (stackedObs, .ok stackedFinal) ∧
      (TreeBorrows.State.initial initial).run (treeActions TreeBorrows.Tag.root 1 events) =
          .ok (treeFinal, treeObs) ∧
      treeObs.map projectObservation = stackedObs.map some ∧
      stackedFinal.value = Int.ofNat treeFinal.value.toNat :=
  Proofs.Semantics.Rust.BorrowRelation.nested_agreement initial events

/-- Allowing any previously issued tag as the operand gives a separating trace.
Two mutable retags from the root issue tags `1` and `2` (paths `[1]` and `[2]`).
The write via the first child faults in Stacked Borrows and succeeds in Tree Borrows. -/
theorem sibling_retag_separates :
    let stacked := [StackedBorrows.Action.retag 0, .retag 0, .write 1 13]
    let tree := [TreeBorrows.Action.retag TreeBorrows.Tag.root .mutable,
      .retag TreeBorrows.Tag.root .mutable, .write [1] 13]
    StackedBorrows.AdmittedTrace stacked ∧
    StackedBorrows.run (StackedBorrows.State.initial 10) stacked =
      ([.retagged 1, .retagged 2], .error (.noGrantingItem 1)) ∧
    ((TreeBorrows.State.initial 10).run tree).toOption.map
      (fun (state, observations) => (state.value, observations)) =
      some (13, [.retagged [1], .retagged [2], .written]) :=
  Proofs.Semantics.Rust.BorrowRelation.sibling_retag_separates

end Silmaril.Semantics.Rust.BorrowRelation
