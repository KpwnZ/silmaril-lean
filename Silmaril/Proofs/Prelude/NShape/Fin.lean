module

public import Silmaril.Prelude.NShape.FinDefs
import Init.Data.List.Lemmas

public section
namespace Silmaril.Proofs.Prelude.NShape.Fin

open Silmaril NShape NFinShape

-- ---------------------------------------------------------------------------
-- NShape → NFinShape → NShape (exact inverse)
-- ---------------------------------------------------------------------------

/-- Converting to `NFinShape` and back is the identity on `NShape`. -/
theorem toNFin_toNShape (s : NShape) : s.toNFin.toNShape = s := by
  induction s with
  | node cs ih =>
    cases cs with
    | nil  => rfl   -- .node [] →ᵢ leaf →ₛ .leaf = .node []
    | cons c cs' =>
      simp only [NShape.toNFin, NFinShape.toNShape]
      congr 1
      conv_rhs => rw [← List.ofFn_get (c :: cs')]
      exact congrArg List.ofFn (funext fun i =>
        ih ((c :: cs').get i) (List.get_mem _ i.val i.isLt))

/-- `toNFin ∘ toNShape` is idempotent on the image of `toNFin`. -/
theorem toNFin_toNShape_toNFin (s : NShape) :
    s.toNFin.toNShape.toNFin = s.toNFin := by
  rw [toNFin_toNShape]

-- ---------------------------------------------------------------------------
-- NFinShape → NShape → NFinShape (selective inverse)
-- ---------------------------------------------------------------------------

/-- `leaf` survives the round-trip. -/
theorem leaf_toNShape_toNFin : NFinShape.leaf.toNShape.toNFin = .leaf := rfl

/-- `node n child` with positive arity rounds trips when all children do.
Note: `node 0 child` does NOT round-trip back (it converts to `NShape.leaf`). -/
theorem node_toNShape_toNFin_of_pos (n : Nat) (child : Fin n → NFinShape)
    (hn : 0 < n)
    (ih : ∀ i : Fin n, (child i).toNShape.toNFin = child i) :
    (NFinShape.node n child).toNShape.toNFin = .node n child := by
  simp only [NFinShape.toNShape]
  -- the resulting child list is non-empty; obtain a cons form
  obtain ⟨c, cs', hcons⟩ : ∃ c cs', List.ofFn (fun i => (child i).toNShape) = c :: cs' := by
    have hlen : (List.ofFn (fun i => (child i).toNShape)).length = n := List.length_ofFn _
    have hne : List.ofFn (fun i => (child i).toNShape) ≠ [] := by
      intro h; simp [h] at hlen; omega
    exact List.exists_cons_of_ne_nil hne
  rw [hcons]
  simp only [NShape.toNFin]
  have hlen_eq : (c :: cs').length = n := by
    have := List.length_ofFn (f := fun i => (child i).toNShape); rw [hcons] at this; exact this
  subst hlen_eq
  -- n is now unified with (c :: cs').length
  congr 1; funext i
  rw [show (c :: cs').get i = (child i).toNShape from by
    rw [← hcons]; exact List.get_ofFn _ i]
  exact ih i

-- ---------------------------------------------------------------------------
-- NFinShape extent (definitional / rfl)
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
      .node n child :: (List.ofFn (fun i => (child i).preorder)).join := rfl

theorem preorder_head (t : NFinShape) : t.preorder.head? = some t := by
  cases t with
  | leaf => rfl
  | node n child => simp [NFinShape.preorder]

/-- Pre-order length equals node count. -/
theorem preorder_length_eq_nodeCount (t : NFinShape) :
    t.preorder.length = t.nodeCount := by
  induction t with
  | leaf => rfl
  | node n child ih =>
    simp only [NFinShape.preorder, NFinShape.nodeCount, List.length_cons]
    suffices h : (List.ofFn (fun i => (child i).preorder)).join.length =
                 (List.ofFn (fun i => (child i).nodeCount)).sum by omega
    rw [List.length_join, List.map_ofFn, Function.comp_def]
    exact congrArg List.sum (congrArg List.ofFn (funext ih))

-- ---------------------------------------------------------------------------
-- toNFin preserves extent
-- (toNShape does NOT preserve extent: (node 0 child).toNShape = NShape.leaf
--  with extent 1, while (node 0 child).extent = 0)
-- ---------------------------------------------------------------------------

/-- `NShape.toNFin` preserves the DFS leaf count. -/
theorem toNFin_extent (s : NShape) : s.toNFin.extent = s.extent := by
  induction s with
  | node cs ih =>
    cases cs with
    | nil  => rfl
    | cons c cs' =>
      simp only [NShape.toNFin, NFinShape.extent, NShape.extent]
      rw [← List.ofFn_get (c :: cs'), List.map_ofFn, Function.comp_def]
      exact congrArg List.sum (congrArg List.ofFn (funext fun i =>
        ih ((c :: cs').get i) (List.get_mem _ i.val i.isLt)))

end Silmaril.Proofs.Prelude.NShape.Fin
