module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Histogram.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram

open Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

theorem bucket_nil (j : Nat) : bucket [] j = 0 := rfl

theorem bucket_cons (x : Nat) (rest : List Nat) (j : Nat) :
    bucket (x :: rest) j = bucket rest j + if x = j then 1 else 0 := by
  simp [bucket, List.countP_cons]

theorem bucket_append (a b : List Nat) (j : Nat) : bucket (a ++ b) j = bucket a j + bucket b j := by
  simp [bucket, List.countP_append]

theorem bucket_replicate (n x j : Nat) :
    bucket (List.replicate n x) j = if x = j then n else 0 := by
  simp [bucket, List.countP_replicate]

theorem histogram_getElem (ranks : List Nat) (j : Nat) (hj : j < 64) :
    (histogram ranks)[j] = bucket ranks j := by
  simp [histogram]

theorem bump_getElem (h : Histo) (v n j : Nat) (hj : j < 64) :
    (bump h v n)[j] = h[j] + if v = j then n else 0 := by
  unfold bump
  split
  · rw [Vector.getElem_set]
    split <;> simp_all
  · have : v ≠ j := by omega
    simp [this]

theorem accumulate_getElem (h : Histo) (values : List Nat) (j : Nat) (hj : j < 64) :
    (accumulate h values)[j] = h[j] + bucket values j := by
  induction values generalizing h with
  | nil => simp [accumulate, bucket_nil]
  | cons x rest ih =>
    simp only [accumulate, List.foldl_cons] at ih ⊢
    rw [ih, bump_getElem _ _ _ _ hj, bucket_cons]
    omega

theorem accumulate_zero (values : List Nat) :
    accumulate (Vector.replicate 64 0) values = histogram values := by
  apply Vector.ext
  intro j hj
  rw [accumulate_getElem _ _ _ hj, histogram_getElem _ _ hj]
  simp

private theorem countP_lt_succ (ranks : List Nat) (n : Nat) :
    ranks.countP (· < n + 1) = ranks.countP (· < n) + bucket ranks n := by
  induction ranks with
  | nil => rfl
  | cons x rest ih =>
    rw [bucket_cons]
    simp only [List.countP_cons, ih]
    by_cases h1 : x < n
    · have : x ≠ n := by omega
      have : x < n + 1 := by omega
      simp [*]
      omega
    · by_cases h2 : x = n
      · subst h2; simp; omega
      · have : ¬ x < n + 1 := by omega
        simp [*]

/-- Buckets below `n` account for exactly the registers below `n`. -/
theorem sum_range_bucket (ranks : List Nat) (n : Nat) :
    ((List.range n).map (bucket ranks)).sum = ranks.countP (· < n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, countP_lt_succ]
    simp

/-- Conservation: when every register is below 64, the 64 buckets count them all. -/
theorem sum_buckets (ranks : List Nat) (bounded : ∀ x ∈ ranks, x < 64) :
    ((List.range 64).map (bucket ranks)).sum = ranks.length := by
  rw [sum_range_bucket, List.countP_eq_length]
  simpa using bounded

theorem histogram_toList (ranks : List Nat) :
    (histogram ranks).toList = (List.range 64).map (bucket ranks) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [histogram]

theorem bucket_zero_eq_length (ranks : List Nat) :
    bucket ranks 0 = ranks.length ↔ ∀ x ∈ ranks, x = 0 := by
  simp [bucket, List.countP_eq_length]

end Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram
