module

/-! # Unannotated n-ary storage shapes

An `NShape` is an unannotated finitely-branching ordered tree.  Each node
carries an ordered list of child shapes; the **arity** is `childList.length`.
Children are accessed both as a `List NShape` and through a `Fin`-indexed API.

## Downstream seam

`extent` counts the total number of leaves reachable by a depth-first
left-to-right traversal and is the hook for `NBytes`/`NTokens`: a shape of
extent `k` owns a contiguous window of `k` byte/token positions, assigned to
leaves in left-to-right DFS pre-order.

`preorder` visits each sub-shape exactly once—the root first, then the
children's sub-trees left to right recursively.  The ordered traversal
sequence is the **canonical annotation domain** for downstream storage types.

## Policy

* **Leaf (arity 0):** the atomic storage unit with `extent = 1`.
* **Unary (arity 1):** a one-child wrapper; callers that must distinguish
  leaf from unary shall inspect `arity` explicitly.
-/

@[expose] public section
namespace Silmaril

/-- An unannotated finitely-branching ordered tree shape.

Children are stored in a `List NShape`; `arity` is `childList.length`.
Equality is structural: two shapes are equal iff their child lists are equal.
Use `NShape.leaf` for arity 0 and `NShape.unary` for arity 1. -/
inductive NShape : Type where
  | node (children : List NShape) : NShape

namespace NShape

/-- The primitive storage slot: a node with no children, extent 1. -/
@[inline] def leaf : NShape := .node []

/-- A one-child wrapper.  Its extent equals that of the wrapped shape. -/
@[inline] def unary (s : NShape) : NShape := .node [s]

/-- The number of immediate children (the branching factor at the root). -/
@[inline] def arity : NShape → Nat
  | .node cs => cs.length

/-- The immediate children as an ordered list.
`childList s` and `List.ofFn s.children` agree (see `Thms`). -/
@[inline] def childList : NShape → List NShape
  | .node cs => cs

/-- The immediate children as a `Fin arity`-indexed family. -/
@[inline] def children : (s : NShape) → Fin s.arity → NShape
  | .node cs, i => cs.get i

/-- DFS leaf count.

A node with arity 0 contributes 1 (it **is** the leaf storage slot).
A node with arity ≥ 1 contributes the sum of its children's extents.
This is the number of contiguous storage positions owned by this shape. -/
def extent : NShape → Nat
  | .node [] => 1
  | .node cs => (cs.map extent).sum

/-- DFS left-to-right pre-order traversal.

The root appears first; each child's pre-order follows left to right.
Every node appears exactly once; the first element is always the root. -/
def preorder : NShape → List NShape
  | s@(.node cs) => s :: cs.flatMap preorder

/-- Reconstruct a shape from an ordered list of children.
`ofChildList` and `childList` are definitional inverses. -/
@[inline] def ofChildList (cs : List NShape) : NShape := .node cs

/-- Node count in the DFS pre-order sequence (the length of `preorder`). -/
def nodeCount : NShape → Nat
  | .node cs => 1 + (cs.map nodeCount).sum

end NShape
end Silmaril
