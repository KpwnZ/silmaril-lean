module

public import Silmaril.Prelude.NShape.FinDefs
import Init.Data.List.Lemmas
import Mathlib.Data.List.OfFn

public section
namespace Silmaril.Proofs.Prelude.NShape.Fin

open Silmaril NShape NFinShape

-- ---------------------------------------------------------------------------
-- Helper: equality of NFinShape.node with different (but equal) arities
-- ---------------------------------------------------------------------------

/-- If two `NFinShape.node` values have equal arities and their child functions
agree (via the canonical cast), they are equal.  Used to avoid HEq when
proving round-trip theorems. -/
private theorem node_eq_of_len {n₁ n₂ : Nat}
    {f₁ : Fin n₁ → NFinShape} {f₂ : Fin n₂ → NFinShape}
    (h : n₁ = n₂)
    (hf : ∀ i : Fin n₁, f₁ i = f₂ (Fin.cast h i)) :
    NFinShape.node n₁ f₁ = NFinShape.node n₂ f₂ := by
  subst h
  -- After subst, Fin.cast rfl i = i definitionally
  congr 1; funext i; exact hf i

-- ---------------------------------------------------------------------------
-- NShape → NFinShape → NShape (exact inverse)
-- NShape is a nested inductive, so we use a WFR recursive def instead of
-- the `induction` tactic.
-- ---------------------------------------------------------------------------

/-- Converting to `NFinShape` and back is the identity on `NShape`. -/
private def toNFin_toNShape_aux :
    ∀ s : NShape, s.toNFin.toNShape = s
  | .leaf => by simp [NShape.toNFin, NFinShape.toNShape]
  | .node cs => by
      simp only [NShape.toNFin, NFinShape.toNShape]
      congr 1
      rw [← List.ofFn_get cs]
      have heq : (fun i : Fin cs.length => ((cs.get i).toNFin).toNShape) = cs.get := by
        funext i; exact toNFin_toNShape_aux (cs.get i)
      rw [heq]
termination_by s => s
decreasing_by
  simp_wf
  have h := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  omega

theorem toNFin_toNShape (s : NShape) : s.toNFin.toNShape = s :=
  toNFin_toNShape_aux s

-- ---------------------------------------------------------------------------
-- NFinShape → NShape → NFinShape (exact inverse — total, both directions)
-- ---------------------------------------------------------------------------

/-- Converting to `NShape` and back is the identity on `NFinShape`.
Together with `toNFin_toNShape`, this establishes that `NShape` and `NFinShape`
are isomorphic as ordered tree types. -/
theorem toNShape_toNFin (t : NFinShape) : t.toNShape.toNFin = t := by
  induction t with
  | leaf     => simp [NFinShape.toNShape, NShape.toNFin]
  | node n child ih =>
    simp only [NFinShape.toNShape, NShape.toNFin]
    -- Goal: .node (List.ofFn f).length (fun i => ((List.ofFn f).get i).toNFin) = .node n child
    -- where f = fun i => (child i).toNShape
    apply node_eq_of_len List.length_ofFn
    -- Goal: ∀ i : Fin (List.ofFn f).length,
    --   ((List.ofFn f).get i).toNFin = child (Fin.cast (List.length_ofFn _) i)
    intro i
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ih _

/-- `toNFin ∘ toNShape` is idempotent on the image of `toNFin` (corollary). -/
theorem toNFin_toNShape_toNFin (s : NShape) :
    s.toNFin.toNShape.toNFin = s.toNFin := by
  rw [toNFin_toNShape]

-- ---------------------------------------------------------------------------
-- NFinShape extent (definitional / rfl)
-- NFinShape uses structural recursion so equation lemmas are definitional.
-- ---------------------------------------------------------------------------

theorem extent_leaf : NFinShape.leaf.extent = 1 := rfl

theorem extent_node_zero (child : Fin 0 → NFinShape) :
    (NFinShape.node 0 child).extent = 0 := by
  simp [NFinShape.extent, List.ofFn_zero]

theorem extent_node (n : Nat) (child : Fin n → NFinShape) :
    (NFinShape.node n child).extent =
      (List.ofFn (fun i => (child i).extent)).sum := rfl

-- ---------------------------------------------------------------------------
-- NFinShape preorder
-- ---------------------------------------------------------------------------

theorem preorder_leaf : NFinShape.leaf.preorder = [.leaf] := rfl

theorem preorder_node (n : Nat) (child : Fin n → NFinShape) :
    (NFinShape.node n child).preorder =
      .node n child :: (List.ofFn (fun i => (child i).preorder)).flatten := rfl

theorem preorder_head (t : NFinShape) : t.preorder.head? = some t := by
  cases t with
  | leaf        => rfl
  | node n child => simp [NFinShape.preorder]

/-- Pre-order length equals node count. -/
theorem preorder_length_eq_nodeCount (t : NFinShape) :
    t.preorder.length = t.nodeCount := by
  induction t with
  | leaf     => rfl
  | node n child ih =>
    simp only [NFinShape.preorder, NFinShape.nodeCount, List.length_cons]
    suffices h : (List.ofFn (fun i => (child i).preorder)).flatten.length =
                 (List.ofFn (fun i => (child i).nodeCount)).sum by omega
    rw [List.length_flatten, List.map_ofFn, Function.comp_def]
    exact congrArg List.sum (congrArg List.ofFn (funext ih))

-- ---------------------------------------------------------------------------
-- Extent preservation: toNFin and toNShape both preserve extent
-- NShape is a nested inductive, so toNFin_extent uses a WFR recursive def.
-- ---------------------------------------------------------------------------

/-- `NShape.toNFin` preserves the DFS leaf count. -/
private def toNFin_extent_aux :
    ∀ s : NShape, s.toNFin.extent = s.extent
  | .leaf => by simp [NShape.toNFin, NFinShape.extent, NShape.extent]
  | .node cs => by
      simp only [NShape.toNFin, NFinShape.extent, NShape.extent]
      rw [← List.ofFn_get cs, List.map_ofFn, Function.comp_def]
      congr 1
      have heq : (fun i : Fin cs.length => ((cs.get i).toNFin).extent) =
                 (fun i => NShape.extent (cs.get i)) := by
        funext i; exact toNFin_extent_aux (cs.get i)
      rw [heq]
termination_by s => s
decreasing_by
  simp_wf
  have h := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  omega

theorem toNFin_extent (s : NShape) : s.toNFin.extent = s.extent :=
  toNFin_extent_aux s

/-- `NFinShape.toNShape` preserves the DFS leaf count. -/
theorem toNShape_extent (t : NFinShape) : t.toNShape.extent = t.extent := by
  induction t with
  | leaf     => simp [NFinShape.toNShape, NShape.extent, NFinShape.extent]
  | node n child ih =>
    simp only [NFinShape.toNShape, NShape.extent, NFinShape.extent]
    rw [List.map_ofFn, Function.comp_def]
    exact congrArg List.sum (congrArg List.ofFn (funext ih))

end Silmaril.Proofs.Prelude.NShape.Fin
