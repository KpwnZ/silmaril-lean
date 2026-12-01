module

public import Silmaril.Prelude.ChunkSeq.Balanced.Defs
public import Init.Data.Nat.Lemmas
import Init.Omega

/-! A logical shape for packed extents. Each node separates two ordered subshapes by one
middle slot. The middle slots can represent extents themselves, or the separators between
leaf extents. The empty shape has zero middle slots and one leaf position. The shape carries
no payloads, widths, or cached counts. -/

@[expose] public section
namespace Silmaril.Span

inductive ExtentShape where
  | empty
  | node (left right : ExtentShape)

namespace ExtentShape

open ChunkSeq.Balanced (Side)
universe u

/-- Number of middle slots. In the leaf interpretation there is one more leaf than slot. -/
def size : ExtentShape → Nat
  | .empty => 0
  | .node left right => left.size + 1 + right.size

/-- Maximum number of nodes on a root-to-leaf path. The empty shape has depth zero. -/
def depth : ExtentShape → Nat
  | .empty => 0
  | .node left right => max left.depth right.depth + 1

def mirror : ExtentShape → ExtentShape
  | .empty => .empty
  | .node left right => .node right.mirror left.mirror

/-- Turn physical left-packed order into logical order for the selected side. -/
def orient (side : Side) (shape : ExtentShape) : ExtentShape :=
  match side with
  | .left => shape
  | .right => shape.mirror

/-- At a node of positive size `n`, the preferred child has this many middle slots.
It has `2 ^ n.log2` leaves in the leaf interpretation. -/
def packedChildSize (n : Nat) : Nat := 2 ^ n.log2 - 1

/-- Build the logical shape with exactly `n` middle slots. The packed child precedes the
middle slot on the left and follows it on the right. -/
def canonical (side : Side) : Nat → ExtentShape
  | 0 => .empty
  | n + 1 =>
    let packed := packedChildSize (n + 1)
    let rest := n - packed
    match side with
    | .left => .node (canonical .left packed) (canonical .left rest)
    | .right => .node (canonical .right rest) (canonical .right packed)
termination_by n => n
decreasing_by
  all_goals
    have h := Nat.log2_self_le (n := n + 1) (by omega)
    dsimp [packed, rest, packedChildSize] at *
    omega

/-- Local packing in left-to-right storage order. The total size determines the other
child once the packed child's size is fixed. -/
def IsLeftPacked : ExtentShape → Prop
  | .empty => True
  | .node left right =>
    left.size = packedChildSize (left.size + 1 + right.size) ∧
      left.IsLeftPacked ∧ right.IsLeftPacked

/-- Local packing in logical order, with the preferred child on `side`. -/
def IsCanonical (side : Side) (shape : ExtentShape) : Prop :=
  (shape.orient side).IsLeftPacked

/-- Traverse the logical shape in order. The leaf and middle callbacks each receive an
ordinal from their own sequence, shifted by `base`. At a node the middle ordinal is
`base + left.size` and both right sequences start at `base + left.size + 1`.
Supply the empty list for the positions unused by a particular interpretation. -/
def inOrder {α : Type u} (leaf middle : Nat → List α) : ExtentShape → Nat → List α
  | .empty, base => leaf base
  | .node left right, base =>
    let pivot := base + left.size
    inOrder leaf middle left base ++ middle pivot ++ inOrder leaf middle right (pivot + 1)

end ExtentShape
end Silmaril.Span
