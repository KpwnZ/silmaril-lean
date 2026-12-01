module

/-! # Unannotated n-ary storage shapes

An `NShape` is an unannotated finitely-branching ordered tree.  It has two
constructors:

* `leaf` — the **atomic storage slot** (extent 1, arity 0).
* `node cs` — an **internal node** with an ordered list of children `cs`.
  When `cs = []` this is an **empty branch** (extent 0, arity 0), which is
  distinct from `leaf`.

This two-constructor design mirrors `NFinShape` exactly and makes the
`NShape ↔ NFinShape` conversions total exact inverses (see `FinDefs`/`FinThms`).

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
* **Empty node (arity 0):** distinct from `leaf`; contributes `extent = 0`.
* **Unary (arity 1):** a one-child wrapper; callers that must distinguish
  leaf from unary shall inspect `arity` explicitly.
-/

@[expose] public section
namespace Silmaril

/-- An unannotated finitely-branching ordered tree shape.

Two constructors:
* `leaf`     — atomic storage slot; `arity = 0`, `extent = 1`.
* `node cs`  — internal node; `arity = cs.length`.
  `node []` is an **empty branch** (`extent = 0`), distinct from `leaf`. -/
inductive NShape : Type where
  | leaf : NShape
  | node (children : List NShape) : NShape

namespace NShape

/-- A one-child wrapper.  Its extent equals that of the wrapped shape. -/
@[inline] def unary (s : NShape) : NShape := .node [s]

/-- The number of immediate children (the branching factor at the root).
`leaf` has arity 0; `node cs` has arity `cs.length`. -/
@[inline] def arity : NShape → Nat
  | .leaf    => 0
  | .node cs => cs.length

/-- The immediate children as an ordered list.
`leaf.childList = []`; `(node cs).childList = cs`.
`childList s` and `List.ofFn s.children` agree (see `Thms`). -/
@[inline] def childList : NShape → List NShape
  | .leaf    => []
  | .node cs => cs

/-- The immediate children as a `Fin arity`-indexed family. -/
@[inline] def children : (s : NShape) → Fin s.arity → NShape
  | .leaf,    i => i.elim0
  | .node cs, i => cs.get i

/-- DFS leaf count.

* `leaf` contributes 1 (the atomic storage slot).
* `node cs` contributes the sum of its children's extents;
  `node []` contributes 0 (empty branch, no storage). -/
def extent : NShape → Nat
  | .leaf    => 1
  | .node cs => (cs.map extent).sum

/-- DFS left-to-right pre-order traversal.

The root appears first; each child's pre-order follows left to right.
Every node appears exactly once; the first element is always the root. -/
def preorder : NShape → List NShape
  | t@(.leaf)    => [t]
  | t@(.node cs) => t :: cs.flatMap preorder

/-- Reconstruct a shape from an ordered list of children.
`ofChildList` and `childList` are definitional inverses on `node` values.
Note: `ofChildList [] = node [] ≠ leaf`. -/
@[inline] def ofChildList (cs : List NShape) : NShape := .node cs

/-- Node count in the DFS pre-order sequence (the length of `preorder`). -/
def nodeCount : NShape → Nat
  | .leaf    => 1
  | .node cs => 1 + (cs.map nodeCount).sum

end NShape
end Silmaril
