module

public import Silmaril.Prelude.NShape.Defs
import Silmaril.Proofs.Prelude.NShape

/-! Public theorems about `NShape`.  Proofs are in `Silmaril.Proofs.Prelude.NShape`. -/

public section
namespace Silmaril.NShape

-- ---------------------------------------------------------------------------
-- Arity and child-list API
-- ---------------------------------------------------------------------------

/-- `childList` has length equal to `arity`. -/
theorem childList_length (s : NShape) : s.childList.length = s.arity :=
  Silmaril.Proofs.Prelude.NShape.childList_length s

/-- `children` retrieves the same element as `List.get` on `childList`. -/
theorem children_eq_get (s : NShape) (i : Fin s.arity) :
    s.children i = s.childList.get i :=
  Silmaril.Proofs.Prelude.NShape.children_eq_get s i

/-- `List.ofFn s.children` equals `s.childList` (Fin-indexed ↔ list equivalence). -/
theorem ofFn_children_eq_childList (s : NShape) :
    List.ofFn s.children = s.childList :=
  Silmaril.Proofs.Prelude.NShape.ofFn_children_eq_childList s

-- ---------------------------------------------------------------------------
-- Structural inverses
-- ---------------------------------------------------------------------------

/-- `ofChildList (s.childList) = s` (reconstruction from the child list). -/
theorem ofChildList_childList (s : NShape) : ofChildList s.childList = s :=
  Silmaril.Proofs.Prelude.NShape.ofChildList_childList s

/-- `(ofChildList cs).childList = cs` (the child list survives a round-trip). -/
theorem childList_ofChildList (cs : List NShape) :
    (ofChildList cs).childList = cs :=
  Silmaril.Proofs.Prelude.NShape.childList_ofChildList cs

/-- Two shapes are equal iff their child lists are equal. -/
theorem eq_iff_childList_eq (s t : NShape) :
    s = t ↔ s.childList = t.childList :=
  Silmaril.Proofs.Prelude.NShape.eq_iff_childList_eq s t

-- ---------------------------------------------------------------------------
-- Extent (storage-slot count)
-- ---------------------------------------------------------------------------

/-- `leaf` has extent 1: it is the atomic storage unit. -/
theorem extent_leaf : leaf.extent = 1 := rfl

/-- Any arity-0 node has extent 1. -/
theorem extent_node_zero (cs : List NShape) (h : cs = []) :
    (NShape.node cs).extent = 1 :=
  Silmaril.Proofs.Prelude.NShape.extent_node_zero cs h

/-- A non-empty node's extent is the sum of its children's extents.
This is the key computation for downstream storage adapters (`NBytes`, `NTokens`). -/
theorem extent_node_ne {cs : List NShape} (hne : cs ≠ []) :
    (NShape.node cs).extent = (cs.map extent).sum :=
  Silmaril.Proofs.Prelude.NShape.extent_node_ne hne

-- ---------------------------------------------------------------------------
-- Ordered pre-order traversal
-- ---------------------------------------------------------------------------

/-- Pre-order unfolds to root ++ flatMap of children's pre-orders. -/
theorem preorder_eq (s : NShape) :
    s.preorder = s :: s.childList.flatMap preorder :=
  Silmaril.Proofs.Prelude.NShape.preorder_eq s

/-- The head of the pre-order sequence is always the shape itself. -/
theorem preorder_head (s : NShape) : s.preorder.head? = some s :=
  Silmaril.Proofs.Prelude.NShape.preorder_head s

/-- The pre-order sequence length equals the node count. -/
theorem preorder_length_eq_nodeCount (s : NShape) :
    s.preorder.length = s.nodeCount :=
  Silmaril.Proofs.Prelude.NShape.preorder_length_eq_nodeCount s

-- ---------------------------------------------------------------------------
-- Decidable equality
-- ---------------------------------------------------------------------------

/-- Structural equality on `NShape` is decidable. -/
instance : DecidableEq NShape := fun s t =>
  Silmaril.Proofs.Prelude.NShape.decEq s t

end Silmaril.NShape
