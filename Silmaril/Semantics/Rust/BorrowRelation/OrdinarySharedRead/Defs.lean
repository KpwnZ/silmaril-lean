module

public import Silmaril.Semantics.Rust.RustBelt.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead

/-- The ordinary RustBelt word corresponding to one unsigned byte. -/
def wordOfByte (byte : UInt8) : RustBelt.Word := BitVec.ofNat 32 byte.toNat

/-- The first child issued by a shared retag from the initial Tree Borrows root. -/
def treeTag : TreeBorrows.Tag := [1]

/-- The selected numeric tag is the top item and has a shared read grant. -/
def TopShared (stack : StackedBorrows.POPL20.Stack) (tag : Nat) : Prop :=
  ∃ permission protector below,
    (permission = .sharedRO ∨ permission = .sharedRW) ∧
      stack = ⟨permission, .tagged tag, protector⟩ :: below

/-- A fixed ordinary slot, a shared stack grant for the same location's byte,
and the tree reached by the canonical shared retag on that byte. -/
structure Related (belt : RustBelt.State) (location : RustBelt.Location)
    (stack : StackedBorrows.POPL20.Stack) (tag : Nat) (byte : UInt8)
    (tree : TreeBorrows.State) : Prop where
  ordinary : belt.ordinaryWord location = some (wordOfByte byte)
  topShared : TopShared stack tag
  treeShared : (TreeBorrows.State.initial byte).step (.retag .root .shared) =
    .ok (tree, .retagged treeTag)

/-- Every handle in the history resolves to the selected ordinary slot. -/
def HandlesAt (belt : RustBelt.State) (location : RustBelt.Location)
    (handles : List RustBelt.Handle) : Prop :=
  ∀ handle ∈ handles, belt.handles[handle]? = some location

/-- Observe the separate memory byte after the POPL20 borrow check succeeds. -/
def stackRead (byte : UInt8) (calls : StackedBorrows.POPL20.ActiveCalls)
    (tag : Nat) (stack : StackedBorrows.POPL20.Stack) :
    Option (StackedBorrows.POPL20.Stack × UInt8) := do
  let (_, next) ← StackedBorrows.POPL20.access1 stack .read (.tagged tag) calls
  return (next, byte)

/-- Perform `count` reads through the selected tag, threading the returned stack.
The allocated byte and active call list are fixed throughout the history. -/
def stackReads (byte : UInt8) (calls : StackedBorrows.POPL20.ActiveCalls) (tag : Nat) :
    StackedBorrows.POPL20.Stack → Nat → Option (StackedBorrows.POPL20.Stack × List UInt8)
  | stack, 0 => some (stack, [])
  | stack, count + 1 => do
    let (next, value) ← stackRead byte calls tag stack
    let (final, values) ← stackReads byte calls tag next count
    return (final, value :: values)

end Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead
