module

public import Silmaril.Prelude.Span.ExtentShape.Defs
public import Init.Data.List.Range
import Silmaril.Proofs.Prelude.Span.ExtentShape.Canonical
import Silmaril.Proofs.Prelude.Span.ExtentShape.Balanced

public section
namespace Silmaril.Span.ExtentShape

open Silmaril.ChunkSeq.Balanced (Side Seq Tree)

universe u

theorem canonical_zero (side : Side) : canonical side 0 = .empty := by rw [canonical]

theorem packed_leaf_count (n : Nat) : packedChildSize n + 1 = 2 ^ n.log2 :=
  Nat.sub_add_cancel Nat.one_le_two_pow

theorem canonical_succ_left (n : Nat) :
    canonical .left (n + 1) =
      .node (canonical .left (packedChildSize (n + 1)))
        (canonical .left (n - packedChildSize (n + 1))) := by rw [canonical]

theorem canonical_succ_right (n : Nat) :
    canonical .right (n + 1) =
      .node (canonical .right (n - packedChildSize (n + 1)))
        (canonical .right (packedChildSize (n + 1))) := by rw [canonical]

theorem mirror_mirror (shape : ExtentShape) : shape.mirror.mirror = shape :=
  Proofs.Span.ExtentShape.mirror_mirror shape

theorem size_mirror (shape : ExtentShape) : shape.mirror.size = shape.size :=
  Proofs.Span.ExtentShape.size_mirror shape

theorem depth_mirror (shape : ExtentShape) : shape.mirror.depth = shape.depth :=
  Proofs.Span.ExtentShape.depth_mirror shape

theorem mirror_canonical_left (n : Nat) : (canonical .left n).mirror = canonical .right n :=
  Proofs.Span.ExtentShape.mirror_canonical_left n

theorem mirror_canonical_right (n : Nat) : (canonical .right n).mirror = canonical .left n := by
  rw [← mirror_canonical_left, mirror_mirror]

theorem orient_canonical_left (side : Side) (n : Nat) :
    (canonical .left n).orient side = canonical side n := by
  cases side with | left => rfl | right => exact mirror_canonical_left n

theorem size_canonical (side : Side) (n : Nat) : (canonical side n).size = n :=
  Proofs.Span.ExtentShape.size_canonical side n

/-- The recursive packing condition characterizes a unique shape for each side and size. -/
theorem isCanonical_iff_eq (side : Side) (shape : ExtentShape) :
    shape.IsCanonical side ↔ shape = canonical side shape.size :=
  Proofs.Span.ExtentShape.isCanonical_iff_eq side shape

/-- A shape of depth `d` has at most `2 ^ d - 1` middle slots. -/
theorem size_lt_two_pow_depth (shape : ExtentShape) : shape.size < 2 ^ shape.depth :=
  Proofs.Span.ExtentShape.size_lt_two_pow_depth shape

/-- Both orientations attain the least depth that can hold `n` middle slots. In the leaf
interpretation the same bound is `n + 1 ≤ 2 ^ levels`. -/
theorem canonical_depth_le_iff (side : Side) (n levels : Nat) :
    (canonical side n).depth ≤ levels ↔ n < 2 ^ levels :=
  Proofs.Span.ExtentShape.canonical_depth_le_iff side n levels

theorem depth_canonical (side : Side) {n : Nat} (nonempty : 0 < n) :
    (canonical side n).depth = n.log2 + 1 :=
  Proofs.Span.ExtentShape.canonical_depth side nonempty

/-- Middle slots occupy consecutive logical positions starting at the given prefix. -/
theorem middle_ordinals (shape : ExtentShape) (base : Nat) :
    shape.inOrder (fun _ => []) (fun i => [i]) base = List.range' base shape.size :=
  Proofs.Span.ExtentShape.middle_ordinals shape base

/-- The leaf interpretation has `size + 1` consecutive logical positions. -/
theorem leaf_ordinals (shape : ExtentShape) (base : Nat) :
    shape.inOrder (fun i => [i]) (fun _ => []) base = List.range' base (shape.size + 1) :=
  Proofs.Span.ExtentShape.leaf_ordinals shape base

/-- A physical shape observation of a balanced sequence gives the canonical logical shape
once oriented by the sequence's side. The observation only needs the empty and node equations. -/
theorem canonical_of_balanced_seq {α : Type u} {side : Side} (seq : Seq side α)
    (observe : Tree α → ExtentShape) (observeEmpty : observe .empty = .empty)
    (observeNode : ∀ n l v r, observe (.node n l v r) = .node (observe l) (observe r)) :
    (observe seq.val).orient side = canonical side seq.size :=
  Proofs.Span.ExtentShape.canonical_of_balanced_seq observeEmpty observeNode seq

end Silmaril.Span.ExtentShape
