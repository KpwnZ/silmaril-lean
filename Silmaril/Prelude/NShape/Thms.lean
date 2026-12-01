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
    s.children i =
      s.childList.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (childList_length s).symm⟩ :=
  Silmaril.Proofs.Prelude.NShape.children_eq_get s i

/-- `List.ofFn s.children` equals `s.childList` (Fin-indexed ↔ list equivalence). -/
theorem ofFn_children_eq_childList (s : NShape) :
    List.ofFn s.children = s.childList :=
  Silmaril.Proofs.Prelude.NShape.ofFn_children_eq_childList s

-- ---------------------------------------------------------------------------
-- Structural inverses (node values only)
-- ---------------------------------------------------------------------------

/-- `(ofChildList cs).childList = cs` — `ofChildList` is a left-inverse of `childList`
on `node` values. -/
theorem childList_ofChildList (cs : List NShape) :
    (ofChildList cs).childList = cs :=
  Silmaril.Proofs.Prelude.NShape.childList_ofChildList cs

-- Note: `ofChildList (s.childList) = s` does NOT hold for `leaf`:
-- `ofChildList (leaf.childList) = node [] ≠ leaf`.
-- For the full two-way roundtrip see `NShape.toNFin_toNShape` (FinThms).

-- ---------------------------------------------------------------------------
-- Extent (storage-slot count)
-- ---------------------------------------------------------------------------

/-- `leaf` has extent 1: it is the atomic storage unit. -/
theorem extent_leaf : leaf.extent = 1 :=
  Silmaril.Proofs.Prelude.NShape.extent_leaf

/-- `node cs` extent is the sum of its children's extents.
Holds for all `cs` including `cs = []` (empty node has extent 0). -/
theorem extent_node (cs : List NShape) :
    (node cs).extent = (cs.map extent).sum :=
  Silmaril.Proofs.Prelude.NShape.extent_node cs

-- ---------------------------------------------------------------------------
-- Ordered pre-order traversal
-- ---------------------------------------------------------------------------

/-- Pre-order unfolds to root ++ flatMap of children's pre-orders. -/
theorem preorder_eq (s : NShape) :
    s.preorder = s :: s.childList.flatMap preorder :=
  Silmaril.Proofs.Prelude.NShape.preorder_eq s

/-- The head of the pre-order traversal is always the shape itself. -/
theorem preorder_head (s : NShape) : s.preorder.head? = some s :=
  Silmaril.Proofs.Prelude.NShape.preorder_head s

/-- The pre-order sequence length equals the node count. -/
theorem preorder_length_eq_nodeCount (s : NShape) :
    s.preorder.length = s.nodeCount :=
  Silmaril.Proofs.Prelude.NShape.preorder_length_eq_nodeCount s

end Silmaril.NShape
