module

public import Silmaril.Prelude.NShape.FinDefs
import Silmaril.Proofs.Prelude.NShape.Fin

/-! Public theorems about `NFinShape` and its conversions to/from `NShape`.
Proofs are in `Silmaril.Proofs.Prelude.NShape.Fin`. -/

public section
namespace Silmaril

-- ---------------------------------------------------------------------------
-- Structural inverses
-- ---------------------------------------------------------------------------

/-- `NShape → NFinShape → NShape` is the exact identity.

This is the main structural inverse: the list-backed representation is a
retract of the Fin-indexed one. -/
theorem NShape.toNFin_toNShape (s : NShape) : s.toNFin.toNShape = s :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNFin_toNShape s

/-- Re-applying `toNFin` after the round-trip recovers the original `toNFin s`. -/
theorem NShape.toNFin_toNShape_toNFin (s : NShape) :
    s.toNFin.toNShape.toNFin = s.toNFin :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNFin_toNShape_toNFin s

/-- `NFinShape.leaf` survives the round-trip. -/
theorem NFinShape.leaf_toNShape_toNFin :
    NFinShape.leaf.toNShape.toNFin = .leaf :=
  Silmaril.Proofs.Prelude.NShape.Fin.leaf_toNShape_toNFin

/-- `node n child` with positive arity survives the round-trip given its children do.

**Design note:** `node 0 child` does **not** survive: it maps to `NShape.node []`
(which equals `NShape.leaf`) and converts back to `NFinShape.leaf ≠ node 0 child`.
The asymmetry is fundamental: `NShape` merges the leaf and empty-node concepts. -/
theorem NFinShape.node_toNShape_toNFin_of_pos {n : Nat} (child : Fin n → NFinShape)
    (hn : 0 < n)
    (ih : ∀ i : Fin n, (child i).toNShape.toNFin = child i) :
    (NFinShape.node n child).toNShape.toNFin = .node n child :=
  Silmaril.Proofs.Prelude.NShape.Fin.node_toNShape_toNFin_of_pos n child hn ih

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
      .node n child :: (List.ofFn (fun i => (child i).preorder)).join :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_node n child

/-- The head of the pre-order traversal is always the shape itself. -/
theorem NFinShape.preorder_head (t : NFinShape) : t.preorder.head? = some t :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_head t

/-- Pre-order length equals node count. -/
theorem NFinShape.preorder_length_eq_nodeCount (t : NFinShape) :
    t.preorder.length = t.nodeCount :=
  Silmaril.Proofs.Prelude.NShape.Fin.preorder_length_eq_nodeCount t

-- ---------------------------------------------------------------------------
-- toNFin preserves extent
-- ---------------------------------------------------------------------------

/-- `NShape.toNFin` preserves the DFS leaf count.

Note: `NFinShape.toNShape` does **not** preserve extent in general:
`(node 0 child).toNShape = NShape.leaf` has extent 1, but `(node 0 child).extent = 0`. -/
theorem NShape.toNFin_extent (s : NShape) : s.toNFin.extent = s.extent :=
  Silmaril.Proofs.Prelude.NShape.Fin.toNFin_extent s

end Silmaril
