module

public import Silmaril.Prelude.Span.ExtentShape.Defs
public import Init.Data.List.Range
import Init.Omega

public section
namespace Silmaril.Proofs.Span.ExtentShape

open Silmaril.Span.ExtentShape
open Silmaril.ChunkSeq.Balanced (Side)

private theorem packed_le (n : Nat) : packedChildSize (n + 1) ≤ n := by
  have lower := Nat.log2_self_le (n := n + 1) (by omega)
  unfold packedChildSize
  omega

private theorem rest_le_packed (n : Nat) : n - packedChildSize (n + 1) ≤ packedChildSize (n + 1) := by
  have upper := Nat.lt_log2_self (n := n + 1)
  have positive : 0 < 2 ^ (n + 1).log2 := Nat.two_pow_pos _
  rw [Nat.pow_succ] at upper
  unfold packedChildSize
  omega

theorem mirror_mirror (shape : Span.ExtentShape) : shape.mirror.mirror = shape := by
  induction shape with
  | empty => rfl
  | node left right hl hr => simp only [mirror, hl, hr]

theorem size_mirror (shape : Span.ExtentShape) : shape.mirror.size = shape.size := by
  induction shape with
  | empty => rfl
  | node left right hl hr => simp only [mirror, size, hl, hr]; omega

theorem depth_mirror (shape : Span.ExtentShape) : shape.mirror.depth = shape.depth := by
  induction shape with
  | empty => rfl
  | node left right hl hr => simp only [mirror, depth, hl, hr, Nat.max_comm]

theorem mirror_canonical_left (n : Nat) : (canonical .left n).mirror = canonical .right n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [canonical, canonical]; rfl
    | succ n =>
      have packedSmall : packedChildSize (n + 1) < n + 1 := by have := packed_le n; omega
      have restSmall : n - packedChildSize (n + 1) < n + 1 := by omega
      rw [canonical, canonical, mirror, ih _ restSmall, ih _ packedSmall]

private theorem size_canonical_left (n : Nat) : (canonical .left n).size = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [canonical]; rfl
    | succ n =>
      have packedFits := packed_le n
      have packedSmall : packedChildSize (n + 1) < n + 1 := by omega
      have restSmall : n - packedChildSize (n + 1) < n + 1 := by omega
      rw [canonical, size, ih _ packedSmall, ih _ restSmall]
      omega

theorem size_canonical (side : Side) (n : Nat) : (canonical side n).size = n := by
  cases side with
  | left => exact size_canonical_left n
  | right => rw [← mirror_canonical_left, size_mirror, size_canonical_left]

private theorem canonical_left_packed (n : Nat) : (canonical .left n).IsLeftPacked := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [canonical]; trivial
    | succ n =>
      have packedFits := packed_le n
      have packedSmall : packedChildSize (n + 1) < n + 1 := by omega
      have restSmall : n - packedChildSize (n + 1) < n + 1 := by omega
      rw [canonical, IsLeftPacked, size_canonical_left, size_canonical_left]
      exact ⟨congrArg packedChildSize (by omega), ih _ packedSmall, ih _ restSmall⟩

private theorem leftPacked_eq_canonical {shape : Span.ExtentShape} (h : shape.IsLeftPacked) :
    shape = canonical .left shape.size := by
  induction shape with
  | empty => change _ = canonical .left 0; rw [canonical]
  | node left right hl hr =>
    obtain ⟨packed, hleft, hright⟩ := h
    rw [size, show left.size + 1 + right.size = (left.size + right.size) + 1 by omega, canonical]
    have packed' : packedChildSize (left.size + right.size + 1) = left.size := by
      rwa [show left.size + right.size + 1 = left.size + 1 + right.size by omega, eq_comm]
    rw [packed']
    dsimp only
    rw [Nat.add_sub_cancel_left]
    exact congr (congrArg Span.ExtentShape.node (hl hleft)) (hr hright)

theorem isCanonical_iff_eq (side : Side) (shape : Span.ExtentShape) :
    shape.IsCanonical side ↔ shape = canonical side shape.size := by
  cases side with
  | left =>
    exact ⟨leftPacked_eq_canonical, fun h => h ▸ canonical_left_packed shape.size⟩
  | right =>
    change shape.mirror.IsLeftPacked ↔ shape = canonical .right shape.size
    constructor
    · intro h
      have eq := leftPacked_eq_canonical h
      rw [size_mirror] at eq
      simpa only [mirror_mirror, mirror_canonical_left] using congrArg mirror eq
    · intro h
      have mirrored := congrArg mirror h
      rw [← mirror_canonical_left, mirror_mirror] at mirrored
      rw [mirrored]
      exact canonical_left_packed shape.size

theorem size_lt_two_pow_depth (shape : Span.ExtentShape) : shape.size < 2 ^ shape.depth := by
  induction shape with
  | empty => decide
  | node left right hl hr =>
    let d := max left.depth right.depth
    have leftBound : left.size < 2 ^ d := Nat.lt_of_lt_of_le hl
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_left ..))
    have rightBound : right.size < 2 ^ d := Nat.lt_of_lt_of_le hr
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_right ..))
    change left.size + 1 + right.size < 2 ^ (d + 1)
    rw [Nat.pow_succ]
    omega

private theorem depth_le_of_leftPacked {shape : Span.ExtentShape} (packed : shape.IsLeftPacked)
    {levels : Nat} (bound : shape.size < 2 ^ levels) : shape.depth ≤ levels := by
  induction shape generalizing levels with
  | empty => exact Nat.zero_le _
  | node left right hl hr =>
    cases levels with
    | zero =>
      change left.size + 1 + right.size < 1 at bound
      omega
    | succ levels =>
      obtain ⟨preferred, leftPacked, rightPacked⟩ := packed
      let n := left.size + 1 + right.size
      have npos : n ≠ 0 := by dsimp [n]; omega
      have logBound : n.log2 ≤ levels := Nat.le_of_lt_succ ((Nat.log2_lt npos).2 bound)
      have restBound := rest_le_packed (left.size + right.size)
      rw [show left.size + right.size + 1 = n by dsimp [n]; omega, ← preferred] at restBound
      have rightLE : right.size ≤ left.size := by omega
      have capacity := Nat.pow_le_pow_right Nat.zero_lt_two logBound
      have positive : 0 < 2 ^ n.log2 := Nat.two_pow_pos _
      change left.size = 2 ^ n.log2 - 1 at preferred
      have leftLT : left.size < 2 ^ levels := by omega
      exact Nat.succ_le_succ (Nat.max_le.2
        ⟨hl leftPacked leftLT, hr rightPacked (Nat.lt_of_le_of_lt rightLE leftLT)⟩)

private theorem depth_le_of_isCanonical {side : Side} {shape : Span.ExtentShape}
    (packed : shape.IsCanonical side) {levels : Nat} (bound : shape.size < 2 ^ levels) :
    shape.depth ≤ levels := by
  cases side with
  | left => exact depth_le_of_leftPacked packed bound
  | right =>
    rw [← depth_mirror shape]
    apply depth_le_of_leftPacked packed
    change shape.mirror.size < 2 ^ levels
    rwa [size_mirror]

theorem canonical_depth_le_iff (side : Side) (n levels : Nat) :
    (canonical side n).depth ≤ levels ↔ n < 2 ^ levels := by
  have count := size_canonical side n
  constructor
  · intro h
    rw [← count]
    exact Nat.lt_of_lt_of_le (size_lt_two_pow_depth _) (Nat.pow_le_pow_right Nat.zero_lt_two h)
  · intro h
    apply depth_le_of_isCanonical ((isCanonical_iff_eq side _).2 (by rw [count]))
    rwa [count]

theorem canonical_depth (side : Side) {n : Nat} (nonempty : 0 < n) :
    (canonical side n).depth = n.log2 + 1 := by
  have upper := (canonical_depth_le_iff side n _).2 Nat.lt_log2_self
  have fits := (canonical_depth_le_iff side n _).1 (Nat.le_refl _)
  have lower := (Nat.log2_lt (Nat.ne_of_gt nonempty)).2 fits
  omega

theorem middle_ordinals (shape : Span.ExtentShape) (base : Nat) :
    shape.inOrder (fun _ => []) (fun i => [i]) base = List.range' base shape.size := by
  induction shape generalizing base with
  | empty => rfl
  | node left right hl hr =>
    simp only [inOrder, size, hl, hr]
    rw [← List.range'_1_concat, Nat.add_assoc base left.size 1, List.range'_append_1]

theorem leaf_ordinals (shape : Span.ExtentShape) (base : Nat) :
    shape.inOrder (fun i => [i]) (fun _ => []) base = List.range' base (shape.size + 1) := by
  induction shape generalizing base with
  | empty => rfl
  | node left right hl hr =>
    simp only [inOrder, size, List.append_nil, hl, hr]
    rw [Nat.add_assoc base left.size 1, List.range'_append_1]
    congr 1

end Silmaril.Proofs.Span.ExtentShape
