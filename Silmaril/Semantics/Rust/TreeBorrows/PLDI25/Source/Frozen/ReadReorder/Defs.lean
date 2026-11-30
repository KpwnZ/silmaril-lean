module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

/-- The ordered sibling and child links of a borrow tree. -/
inductive Tree.Shape where
  | empty
  | branch (sibling child : Shape)

@[expose] def Tree.shape : Tree → Tree.Shape
  | .empty => .empty
  | .branch _ sibling child => .branch sibling.shape child.shape

@[expose] def State.blockShapes (s : State) : Block → Option Tree.Shape :=
  fun b => (s.blocks b).map Tree.shape

abbrev PrimStep := Source.PrimStep BaseStep
abbrev Steps := Source.Steps BaseStep
abbrev NoTerminationWithin := Source.NoTerminationWithin BaseStep

/-- `equivalence_def.v:eventually_equal` at a specified bound, on ordered-tree
states with the frozen Copy and Let heads. Both chains have exactly the same
endpoint expression and state. The stopping test is on expressions strictly
before the bound, and each counted primitive step spawns no threads. -/
@[expose] def EventuallyEqualAt (a b : Expr) (n : Nat) : Prop :=
  ∀ s, StateWF s → NoTerminationWithin a s n ∧ NoTerminationWithin b s n ∧
    ∀ last final, Steps n a s last final ↔ Steps n b s last final

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
