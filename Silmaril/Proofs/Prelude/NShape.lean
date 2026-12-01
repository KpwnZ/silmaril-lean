module

public import Silmaril.Prelude.NShape.Defs
import Init.Data.List.Lemmas
import Mathlib.Data.List.OfFn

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
    s.children i =
      s.childList.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (childList_length s).symm⟩ := by
  cases s with
  | leaf    => exact i.elim0
  | node cs => rfl

/-- `List.ofFn s.children = s.childList` (Fin-indexed ↔ list equivalence). -/
theorem ofFn_children_eq_childList (s : NShape) :
    List.ofFn s.children = s.childList := by
  cases s with
  | leaf    => rfl
  | node cs => exact List.ofFn_get cs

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
theorem extent_leaf : leaf.extent = 1 := by simp [NShape.extent]

/-- `node cs` extent equals the sum of its children's extents (all cs). -/
theorem extent_node (cs : List NShape) :
    (node cs).extent = (cs.map extent).sum := by simp [NShape.extent]

-- Note: (node []).extent = 0  (empty branch contributes no storage)
-- Note: leaf.extent = 1       (atomic slot contributes 1 storage position)

-- ---------------------------------------------------------------------------
-- Ordered pre-order traversal
-- ---------------------------------------------------------------------------

/-- Pre-order unfolds to root ++ flatMap of children's pre-orders. -/
theorem preorder_eq (s : NShape) :
    s.preorder = s :: s.childList.flatMap preorder := by
  cases s <;> simp [NShape.preorder, NShape.childList]

/-- The head of the pre-order sequence is always the shape itself. -/
theorem preorder_head (s : NShape) : s.preorder.head? = some s := by
  cases s <;> simp [NShape.preorder]

/-- `preorder` has length equal to `nodeCount`. -/
private def preorder_length_eq_nodeCount_aux :
    ∀ s : NShape, s.preorder.length = s.nodeCount
  | .leaf => by simp [NShape.preorder, NShape.nodeCount]
  | .node cs => by
      simp only [NShape.preorder, NShape.nodeCount, List.length_cons, List.length_flatMap]
      -- Goal: (cs.map (fun x => x.preorder.length)).sum + 1 = 1 + (cs.map NShape.nodeCount).sum
      suffices h : (cs.map (fun s => s.preorder.length)).sum =
                   (cs.map NShape.nodeCount).sum by omega
      congr 1
      apply List.map_congr_left
      intro s hs
      exact preorder_length_eq_nodeCount_aux s
termination_by s => s
decreasing_by
  simp_wf
  have h1 := List.sizeOf_lt_of_mem hs
  have h2 : sizeOf cs < sizeOf (NShape.node cs) := by simp
  exact Nat.lt_trans h1 h2

theorem preorder_length_eq_nodeCount (s : NShape) :
    s.preorder.length = s.nodeCount :=
  preorder_length_eq_nodeCount_aux s

end Silmaril.Proofs.Prelude.NShape
