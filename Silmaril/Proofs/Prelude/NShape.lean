module

public import Silmaril.Prelude.NShape.Defs
import Init.Data.List.Lemmas

public section
namespace Silmaril.Proofs.Prelude.NShape

open Silmaril NShape

-- ---------------------------------------------------------------------------
-- Auxiliary: boolean equality by mutual structural recursion
-- ---------------------------------------------------------------------------

private mutual
  def beq : NShape → NShape → Bool
    | .node cs, .node ts => beqList cs ts

  def beqList : List NShape → List NShape → Bool
    | [], [] => true
    | [], _ :: _ | _ :: _, [] => false
    | c :: cs', t :: ts' => beq c t && beqList cs' ts'
end

-- ---------------------------------------------------------------------------
-- Correctness of the auxiliary beq
-- ---------------------------------------------------------------------------

private mutual
  theorem beq_iff (s t : NShape) : beq s t = true ↔ s = t := by
    match s, t with
    | .node cs, .node ts =>
      simp only [beq, NShape.node.injEq]
      exact beqList_iff cs ts

  theorem beqList_iff (cs ts : List NShape) : beqList cs ts = true ↔ cs = ts := by
    match cs, ts with
    | [], [] => simp [beqList]
    | [], _ :: _ => simp [beqList]
    | _ :: _, [] => simp [beqList]
    | c :: cs', t :: ts' =>
      simp only [beqList, Bool.and_eq_true, beq_iff c t, beqList_iff cs' ts',
                 List.cons.injEq]
end

-- ---------------------------------------------------------------------------
-- Public interface theorems
-- ---------------------------------------------------------------------------

/-- `childList` length equals the arity. -/
theorem childList_length (s : NShape) : s.childList.length = s.arity := by
  cases s; rfl

/-- `children` retrieves the same element as `List.get` on `childList`. -/
theorem children_eq_get (s : NShape) (i : Fin s.arity) :
    s.children i = s.childList.get i := by
  cases s; rfl

/-- `List.ofFn s.children = s.childList` (Fin-indexed ↔ list equivalence). -/
theorem ofFn_children_eq_childList (s : NShape) :
    List.ofFn s.children = s.childList := by
  cases s with
  | node cs => simp [children, childList, List.ofFn_get]

/-- A leaf (arity 0) has extent 1. -/
theorem extent_leaf : leaf.extent = 1 := rfl

/-- Any arity-0 node has extent 1. -/
theorem extent_node_zero (cs : List NShape) (h : cs = []) :
    (NShape.node cs).extent = 1 := by subst h; rfl

/-- A non-empty node's extent is the sum of its children's extents. -/
theorem extent_node_ne {cs : List NShape} (hne : cs ≠ []) :
    (NShape.node cs).extent = (cs.map extent).sum := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- `preorder` unfolds to root ++ flatMap of children's pre-orders. -/
theorem preorder_eq (s : NShape) :
    s.preorder = s :: s.childList.flatMap preorder := by
  cases s; rfl

/-- The first element of the pre-order traversal is the shape itself. -/
theorem preorder_head (s : NShape) : s.preorder.head? = some s := by
  cases s; rfl

/-- `preorder` has length equal to `nodeCount`. -/
theorem preorder_length_eq_nodeCount (s : NShape) :
    s.preorder.length = s.nodeCount := by
  induction s with
  | node cs ih =>
    simp only [preorder, nodeCount, List.length_cons]
    congr 1
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left ih

/-- `ofChildList` and `childList` are definitional inverses (both directions). -/
theorem childList_ofChildList (cs : List NShape) :
    (ofChildList cs).childList = cs := rfl

theorem ofChildList_childList (s : NShape) :
    ofChildList s.childList = s := by cases s; rfl

/-- Two shapes are equal iff their child lists are equal. -/
theorem eq_iff_childList_eq (s t : NShape) :
    s = t ↔ s.childList = t.childList := by
  cases s; cases t; simp [childList]

/-- Structural equality on `NShape` is decidable. -/
theorem decEq (s t : NShape) : Decidable (s = t) :=
  if h : beq s t then isTrue ((beq_iff s t).mp h)
  else isFalse (fun heq => h ((beq_iff s t).mpr heq))

end Silmaril.Proofs.Prelude.NShape
