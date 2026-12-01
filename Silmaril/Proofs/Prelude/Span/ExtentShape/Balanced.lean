module

public import Silmaril.Prelude.Span.ExtentShape.Defs
import Silmaril.Prelude.ChunkSeq.Balanced.Thms
import Silmaril.Proofs.Prelude.Span.ExtentShape.Canonical
import Init.Omega

public section
namespace Silmaril.Proofs.Span.ExtentShape

open Silmaril.ChunkSeq.Balanced
open Silmaril.Span.ExtentShape

universe u
variable {α : Type u} {observe : Tree α → Span.ExtentShape}
variable (eqEmpty : observe .empty = .empty)
variable (eqNode : ∀ n l v r, observe (.node n l v r) = .node (observe l) (observe r))

/-- Equal child sizes put the next insertion at a power-of-two boundary. -/
private theorem packed_after_push (left right : Nat)
    (preferred : left = packedChildSize (left + 1 + right)) :
    packedChildSize (left + 1 + right + 1) = if left = right then left + 1 + right else left := by
  let n := left + 1 + right
  have positive : 0 < 2 ^ n.log2 := Nat.two_pow_pos _
  have full : left + 1 = 2 ^ n.log2 := by
    change left = 2 ^ n.log2 - 1 at preferred
    omega
  have upper := Nat.lt_log2_self (n := n)
  rw [Nat.pow_succ, ← full] at upper
  have rightLE : right ≤ left := by dsimp [n] at upper; omega
  change packedChildSize (n + 1) = if left = right then n else left
  split
  · next same =>
    have nextSize : n + 1 = 2 ^ (n.log2 + 1) := by
      rw [Nat.pow_succ, ← full]
      dsimp [n]
      omega
    rw [packedChildSize, nextSize, Nat.log2_two_pow, ← nextSize]
    omega
  · next different =>
    have logStable : (n + 1).log2 = n.log2 := by
      apply (Nat.log2_eq_iff (Nat.succ_ne_zero n)).2
      rw [Nat.pow_succ, ← full]
      dsimp [n]
      omega
    simpa only [packedChildSize, logStable] using preferred.symm

include eqEmpty eqNode

private theorem observe_size {tree : Tree α} (sized : tree.WellSized) :
    (observe tree).size = tree.size := by
  induction tree with
  | empty => rw [eqEmpty]; rfl
  | node count left value right hl hr =>
    obtain ⟨hcount, hleft, hright⟩ := sized
    rw [eqNode, size, hl hleft, hr hright]
    exact hcount.symm

private theorem observe_push {tree : Tree α} (sized : tree.WellSized)
    (packed : (observe tree).IsLeftPacked) (item : α) :
    (observe (tree.push item)).IsLeftPacked ∧ (observe (tree.push item)).size = tree.size + 1 := by
  induction tree with
  | empty =>
    rw [Tree.push, eqNode, eqEmpty]
    exact ⟨⟨rfl, trivial, trivial⟩, rfl⟩
  | node count left value right _ hr =>
    have treeSize := observe_size eqEmpty eqNode sized
    obtain ⟨hcount, hleft, hright⟩ := sized
    have leftSize := observe_size eqEmpty eqNode hleft
    have rightSize := observe_size eqEmpty eqNode hright
    have oldPacked := packed
    rw [eqNode, IsLeftPacked, leftSize, rightSize] at packed
    obtain ⟨preferred, leftPacked, rightPacked⟩ := packed
    have nextPreferred := packed_after_push left.size right.size preferred
    simp only [Tree.push]
    split
    · next equal =>
      rw [ite_eq_left (beq_iff_eq.mp equal), ← hcount] at nextPreferred
      rw [eqNode, eqEmpty, IsLeftPacked]
      refine ⟨⟨?_, oldPacked, trivial⟩, ?_⟩
      · simpa only [size, treeSize, Tree.size, Nat.add_zero] using nextPreferred.symm
      · simp only [size, treeSize, Tree.size, Nat.add_zero]
    · next different =>
      have unequal : left.size ≠ right.size := fun h => different (beq_iff_eq.mpr h)
      rw [ite_eq_right unequal] at nextPreferred
      obtain ⟨nextPacked, nextSize⟩ := hr hright rightPacked
      rw [eqNode, IsLeftPacked, size, leftSize, nextSize]
      refine ⟨⟨?_, leftPacked, nextPacked⟩, ?_⟩
      · rw [← Nat.add_assoc]
        exact nextPreferred.symm
      · rw [← Nat.add_assoc, ← hcount]
        rfl

private theorem observe_ofList_reverse (items : List α) :
    (observe (Tree.ofList items.reverse)).IsLeftPacked := by
  induction items with
  | nil => change (observe Tree.empty).IsLeftPacked; rw [eqEmpty]; trivial
  | cons item items ih =>
    rw [List.reverse_cons, Tree.ofList_append]
    have built : (Tree.ofList items.reverse).Canonical := by
      change Tree.ofList items.reverse = Tree.ofList (Tree.ofList items.reverse).toList
      rw [Tree.toList_ofList]
    exact (observe_push eqEmpty eqNode (Tree.wellSized built) ih item).1

theorem canonical_of_balanced_seq {side : Side} (seq : Seq side α) :
    (observe seq.val).orient side = canonical side seq.size := by
  have rebuilt := congrArg Seq.val (Seq.ofList_toList seq)
  change Tree.ofList (side.orient (side.orient seq.val.toList)) = seq.val at rebuilt
  rw [Side.orient_orient] at rebuilt
  have stored : seq.val.Canonical := rebuilt.symm
  have packed : (observe seq.val).IsLeftPacked := by
    rw [← rebuilt, ← List.reverse_reverse seq.val.toList]
    exact observe_ofList_reverse eqEmpty eqNode _
  have count : (observe seq.val).size = seq.size := observe_size eqEmpty eqNode (Tree.wellSized stored)
  have shape := (isCanonical_iff_eq .left (observe seq.val)).mp packed
  rw [shape, count]
  cases side with
  | left => rfl
  | right => exact mirror_canonical_left _

end Silmaril.Proofs.Span.ExtentShape
