module

public import Silmaril.Prelude.NShape.FinDefs
import Silmaril.Proofs.Prelude.NShape.Fin

/-! Public theorems about `NFinShape` and its conversions to/from `NShape`.
Proofs are in `Silmaril.Proofs.Prelude.NShape.Fin`.

## Representation equivalence

`NShape` (list children) and `NFinShape` (Fin-indexed children) are
isomorphic as ordered tree types: the two conversions are total exact inverses.
Both types distinguish `leaf` from `node []` / `node 0 child`, so no
information is lost in either direction. -/

public section
namespace Silmaril

-- ---------------------------------------------------------------------------
-- Structural inverses (both directions, total exact)
-- ---------------------------------------------------------------------------

/-- `NShape → NFinShape → NShape` is the exact identity on all `NShape` values.
`NShape` is isomorphic to `NFinShape`; this is one half of the isomorphism. -/
theorem NShape.toNFin_toNShape (s : NShape) : s.toNFin.toNShape = s :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNFin_toNShape s

/-- `NFinShape → NShape → NFinShape` is the exact identity on all `NFinShape` values.
`NFinShape` is isomorphic to `NShape`; this is the other half of the isomorphism. -/
theorem NFinShape.toNShape_toNFin (t : NFinShape) : t.toNShape.toNFin = t :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNShape_toNFin t

/-- Re-applying `toNFin` after the round-trip recovers the original `toNFin s`
(corollary of `toNFin_toNShape`). -/
theorem NShape.toNFin_toNShape_toNFin (s : NShape) :
    s.toNFin.toNShape.toNFin = s.toNFin :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNFin_toNShape_toNFin s

-- ---------------------------------------------------------------------------
-- NFinShape extent
-- ---------------------------------------------------------------------------

/-- `leaf` has extent 1: it is the atomic storage slot. -/
theorem NFinShape.extent_leaf : NFinShape.leaf.extent = 1 :=
  Silmaril.Proofs.Prelude.NShape.Fin.extent_leaf

/-- `node 0 _` has extent 0 (empty branch contributes no storage slots). -/
theorem NFinShape.extent_node_zero (child : Fin 0 → NFinShape) :
    (NFinShape.node 0 child).extent = 0 :=
  Silmaril.Proofs.Prelude.NShape.Fin.extent_node_zero child

/-- `node n child` extent is the sum of its children's extents (via `List.ofFn`). -/
theorem NFinShape.extent_node (n : Nat) (child : Fin n → NFinShape) :
    (NFinShape.node n child).extent =
      (List.ofFn (fun i => (child i).extent)).sum :=
  Silmaril.Proofs.Prelude.NShape.Fin.extent_node n child

-- ---------------------------------------------------------------------------
-- NFinShape preorder traversal
-- ---------------------------------------------------------------------------

/-- `leaf` pre-order is a singleton. -/
theorem NFinShape.preorder_leaf : NFinShape.leaf.preorder = [.leaf] :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_leaf

/-- `node n child` pre-order: root first, then children left-to-right. -/
theorem NFinShape.preorder_node (n : Nat) (child : Fin n → NFinShape) :
    (NFinShape.node n child).preorder =
      .node n child :: (List.ofFn (fun i => (child i).preorder)).flatten :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_node n child

/-- The head of the pre-order traversal is always the shape itself. -/
theorem NFinShape.preorder_head (t : NFinShape) : t.preorder.head? = some t :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_head t

/-- Pre-order length equals node count. -/
theorem NFinShape.preorder_length_eq_nodeCount (t : NFinShape) :
    t.preorder.length = t.nodeCount :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_length_eq_nodeCount t

-- ---------------------------------------------------------------------------
-- Extent preservation in both directions
-- ---------------------------------------------------------------------------

/-- `NShape.toNFin` preserves the DFS leaf count. -/
theorem NShape.toNFin_extent (s : NShape) : s.toNFin.extent = s.extent :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNFin_extent s

/-- `NFinShape.toNShape` preserves the DFS leaf count. -/
theorem NFinShape.toNShape_extent (t : NFinShape) : t.toNShape.extent = t.extent :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNShape_extent t

end Silmaril
