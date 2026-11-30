module

public import Silmaril.Semantics.Rust.StackedBorrows.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.Thms

/-! Events and observation alignment for nested mutable reborrows of one byte. -/

@[expose] public section

namespace Silmaril.Semantics.Rust.BorrowRelation

/-- Each event uses the newest tag, or the root before the first retag. Both models
execute unprotected mutable retags and whole-location writes. -/
inductive Event where
  | retag
  | write (value : UInt8)

/-- Stacked Borrows starts at tag `0`; each retag makes the next number current. -/
def stackedActions (tag : StackedBorrows.Tag) : List Event → List StackedBorrows.Action
  | [] => []
  | .retag :: rest => .retag tag :: stackedActions (tag + 1) rest
  | .write value :: rest => .write tag (Int.ofNat value.toNat) :: stackedActions tag rest

/-- Tree Borrows starts at the empty path. Append the fresh number on each retag. -/
def treeActions (tag : TreeBorrows.Tag) (fresh : Nat) : List Event → List TreeBorrows.Action
  | [] => []
  | .retag :: rest => .retag tag .mutable :: treeActions (tag ++ [fresh]) (fresh + 1) rest
  | .write value :: rest => .write tag value :: treeActions tag fresh rest

/-- Align write acknowledgements and retag identifiers. The issued number is the last
component of a fresh Tree Borrows path. A read has no Stacked Borrows counterpart
in this fragment. -/
def projectObservation : TreeBorrows.Observation → Option StackedBorrows.Observation
  | .written => some .wrote
  | .retagged tag => tag.getLast?.map .retagged
  | .read _ => none

end Silmaril.Semantics.Rust.BorrowRelation
