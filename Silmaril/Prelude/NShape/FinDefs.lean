module

public import Silmaril.Prelude.NShape.Defs

/-! # Fin-indexed n-ary storage shapes

`NFinShape` is an alternative representation of unannotated finitely-branching
ordered trees where the children are accessed via a genuine `Fin arity`-indexed
function field rather than a `List`.

## Exact representation equivalence

Both `NShape` and `NFinShape` have two structurally distinct arity-0 forms:

| Form               | `NShape`         | `NFinShape`         |
|--------------------|------------------|---------------------|
| Atomic storage     | `leaf`           | `leaf`              |
| Empty internal node| `node []`        | `node 0 child`      |

The conversions `NShape.toNFin` and `NFinShape.toNShape` are **total exact
inverses** in both directions (see `FinThms`):

* `NShape.toNFin_toNShape   : s.toNFin.toNShape = s`  (for all `NShape`)
* `NFinShape.toNShape_toNFin : t.toNShape.toNFin = t`  (for all `NFinShape`)

Both conversions also preserve extent and the ordered child projection.
-/

@[expose] public section
namespace Silmaril

/-- An unannotated finitely-branching ordered tree shape with genuine
`Fin arity`-indexed children.

* `leaf` is the atomic storage slot with extent 1.
* `node arity child` has `arity` children accessed by `child : Fin arity → NFinShape`.
  When `arity = 0` this is an **empty branch** (extent 0), distinct from `leaf`. -/
inductive NFinShape : Type where
  | leaf : NFinShape
  | node (arity : Nat) (child : Fin arity → NFinShape) : NFinShape

namespace NFinShape

/-- DFS leaf count.  A `leaf` contributes 1; a `node` sums its children's extents
(a `node 0 _` contributes 0). -/
def extent : NFinShape → Nat
  | .leaf        => 1
  | .node _ child => (List.ofFn (fun i => (child i).extent)).sum

/-- DFS left-to-right pre-order traversal.
Root first, then each child's subtree left to right. -/
def preorder : NFinShape → List NFinShape
  | t@(.leaf)        => [t]
  | t@(.node _ child) => t :: (List.ofFn (fun i => (child i).preorder)).flatten

/-- Node count equals `preorder.length`. -/
def nodeCount : NFinShape → Nat
  | .leaf        => 1
  | .node _ child => 1 + (List.ofFn (fun i => (child i).nodeCount)).sum

end NFinShape

-- ---------------------------------------------------------------------------
-- Conversions
-- ---------------------------------------------------------------------------

namespace NShape

/-- Convert a list-backed `NShape` to a `Fin`-indexed `NFinShape`.
`leaf` maps to `NFinShape.leaf`; `node cs` maps to `NFinShape.node cs.length (...)`. -/
def toNFin : NShape → NFinShape
  | .leaf    => .leaf
  | .node cs => .node cs.length (fun i => (cs.get i).toNFin)
termination_by s => s
decreasing_by
  simp_wf
  have h1 := List.sizeOf_lt_of_mem (List.get_mem cs i)
  have h2 : sizeOf cs < sizeOf (NShape.node cs) := by simp
  exact Nat.lt_trans h1 h2

end NShape

namespace NFinShape

/-- Convert a `Fin`-indexed `NFinShape` back to a list-backed `NShape`.
`leaf` maps to `NShape.leaf`; `node n child` maps to `NShape.node (List.ofFn ...)`. -/
def toNShape : NFinShape → NShape
  | .leaf        => .leaf
  | .node _ child => .node (List.ofFn (fun i => (child i).toNShape))

end NFinShape
end Silmaril
