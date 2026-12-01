module

public import Silmaril.Prelude.NShape.Defs
import Init.Data.List.Lemmas

public section
namespace Silmaril.Proofs.Prelude.NShape

open Silmaril NShape

-- ---------------------------------------------------------------------------
-- Arity and child-list API
-- ---------------------------------------------------------------------------

/-- `childList` length equals the arity. -/
theorem childList_length (s : NShape) : s.childList.length = s.arity := by
  cases s <;> rfl

/-- `children` retrieves the same element as `List.get` on `childList`. -/
theorem children_eq_get (s : NShape) (i : Fin s.arity) :
    s.children i = s.childList.get i := by
  cases s with
  | leaf    => exact i.elim0
  | node cs => rfl

/-- `List.ofFn s.children = s.childList` (Fin-indexed ↔ list equivalence). -/
theorem ofFn_children_eq_childList (s : NShape) :
    List.ofFn s.children = s.childList := by
  cases s with
  | leaf    => simp [children, childList, List.ofFn_zero]
  | node cs => simp [children, childList, List.ofFn_get]

-- ---------------------------------------------------------------------------
-- Structural inverses (ofChildList / childList on node values)
-- ---------------------------------------------------------------------------

/-- `(ofChildList cs).childList = cs`. -/
theorem childList_ofChildList (cs : List NShape) :
    (ofChildList cs).childList = cs := rfl

-- Note: `ofChildList (s.childList) = s` does NOT hold for `s = leaf`
-- because `ofChildList [] = node [] ≠ leaf`.
-- Use the full roundtrip `NShape.toNFin.toNShape = id` instead (FinThms).

-- ---------------------------------------------------------------------------
-- Extent (storage-slot count)
-- ---------------------------------------------------------------------------

/-- `leaf` has extent 1. -/
theorem extent_leaf : leaf.extent = 1 := rfl

/-- `node cs` extent equals the sum of its children's extents (all cs). -/
theorem extent_node (cs : List NShape) :
    (node cs).extent = (cs.map extent).sum := rfl

-- Note: (node []).extent = 0  (empty branch contributes no storage)
-- Note: leaf.extent = 1       (atomic slot contributes 1 storage position)

-- ---------------------------------------------------------------------------
-- Ordered pre-order traversal
-- ---------------------------------------------------------------------------

/-- Pre-order unfolds to root ++ flatMap of children's pre-orders. -/
theorem preorder_eq (s : NShape) :
    s.preorder = s :: s.childList.flatMap preorder := by
  cases s <;> rfl

/-- The head of the pre-order sequence is always the shape itself. -/
theorem preorder_head (s : NShape) : s.preorder.head? = some s := by
  cases s <;> rfl

/-- `preorder` has length equal to `nodeCount`. -/
theorem preorder_length_eq_nodeCount (s : NShape) :
    s.preorder.length = s.nodeCount := by
  induction s with
  | leaf     => rfl
  | node cs ih =>
    simp only [preorder, nodeCount, List.length_cons]
    congr 1
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left ih

end Silmaril.Proofs.Prelude.NShape
