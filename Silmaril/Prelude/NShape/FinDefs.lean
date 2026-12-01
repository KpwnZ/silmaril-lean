module

public import Silmaril.Prelude.NShape.Defs

/-! # Fin-indexed n-ary storage shapes

`NFinShape` is an alternative representation of unannotated finitely-branching
ordered trees where the children are accessed via a genuine `Fin arity`-indexed
function field rather than a `List`.

## Design note

`NFinShape` has **two** structurally distinct arity-0 forms:
* `leaf` — the atomic storage slot (corresponds to `NShape.leaf`).
* `node 0 child` — an internal node with zero children (empty branch).

`NShape` collapses these two forms into one (`node [] = leaf` by definition).
The conversion `NShape.toNFin` maps `node []` to `NFinShape.leaf`; accordingly
the round-trip `NFinShape → NShape → NFinShape` is only exact for `leaf` and
for `node n child` with `0 < n` (see `FinThms` for the precise statements).
-/

@[expose] public section
namespace Silmaril

/-- An unannotated finitely-branching ordered tree shape with genuine
`Fin arity`-indexed children.

* `leaf` is the atomic storage slot with extent 1.
* `node arity child` has `arity` children accessed by `child : Fin arity → NFinShape`.
  When `arity = 0` this is an **empty branch**, distinct from `leaf`. -/
inductive NFinShape : Type where
  | leaf : NFinShape
  | node (arity : Nat) (child : Fin arity → NFinShape) : NFinShape

namespace NFinShape

/-- DFS leaf count.  A `leaf` contributes 1; a `node` sums its children's extents
(a `node 0 _` contributes 0). -/
def extent : NFinShape → Nat
  | .leaf => 1
  | .node n child => (List.ofFn (fun i => (child i).extent)).sum
termination_by t => t

/-- DFS left-to-right pre-order traversal.
Root first, then each child's subtree left to right. -/
def preorder : NFinShape → List NFinShape
  | t@(.leaf) => [t]
  | t@(.node n child) => t :: (List.ofFn (fun i => (child i).preorder)).join
termination_by t => t

/-- Node count equals `preorder.length`. -/
def nodeCount : NFinShape → Nat
  | .leaf => 1
  | .node n child => 1 + (List.ofFn (fun i => (child i).nodeCount)).sum
termination_by t => t

end NFinShape

-- ---------------------------------------------------------------------------
-- Conversions
-- ---------------------------------------------------------------------------

namespace NShape

/-- Convert a list-backed `NShape` to a `Fin`-indexed `NFinShape`.
`node []` maps to `NFinShape.leaf`; non-empty nodes map to `NFinShape.node`. -/
def toNFin : NShape → NFinShape
  | .node [] => .leaf
  | .node (c :: cs') => .node (c :: cs').length (fun i => ((c :: cs').get i).toNFin)
termination_by s => s

end NShape

namespace NFinShape

/-- Convert a `Fin`-indexed `NFinShape` back to a list-backed `NShape`.
Both `leaf` and `node 0 child` map to `NShape.node []` (= `NShape.leaf`). -/
def toNShape : NFinShape → NShape
  | .leaf => .leaf
  | .node n child => .node (List.ofFn (fun i => (child i).toNShape))
termination_by t => t

end NFinShape
end Silmaril
