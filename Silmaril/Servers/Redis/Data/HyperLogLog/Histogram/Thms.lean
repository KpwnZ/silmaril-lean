module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Histogram.Defs
import Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram.Buckets
import Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram.Registers

public section

namespace Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

/-! ## Buckets over any register list -/

/-- Pointwise: bucket `j` of the histogram counts the registers equal to `j`. -/
theorem histogram_getElem (ranks : List Nat) (j : Nat) (hj : j < 64) :
    (histogram ranks)[j] = bucket ranks j :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.histogram_getElem ranks j hj

/-- The single-accumulator per-register loop, which models `hllRawRegHisto`, computes the
counting histogram. The C four-accumulator split is not covered. -/
theorem accumulate_zero (values : List Nat) :
    accumulate (Vector.replicate 64 0) values = histogram values :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.accumulate_zero values

/-- Buckets below `n` count exactly the registers below `n`. -/
theorem sum_range_bucket (ranks : List Nat) (n : Nat) :
    ((List.range n).map (bucket ranks)).sum = ranks.countP (· < n) :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.sum_range_bucket ranks n

/-- Conservation over the rank domain: 16384 registers below 64 fill the 64
buckets exactly. -/
theorem conservation {ranks : List Nat} (length : ranks.length = 16384)
    (bounded : ∀ x ∈ ranks, x < 64) :
    ((List.range 64).map (bucket ranks)).sum = 16384 ∧ (histogram ranks).toList.sum = 16384 :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.conservation length bounded

/-- The buckets `hllCount` reads plus the registers it drops account for every register. -/
theorem estimator_split (ranks : List Nat) :
    (estimatorBuckets.map (bucket ranks)).sum + excludedRegisters ranks = ranks.length :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.estimator_split ranks

/-! ## Validated HLL strings -/

/-- The C histogram of the dense and sparse loops is the counting histogram of
the validated register vector, and both are `none` together. -/
theorem redisHisto_eq (bytes : Bytes) : redisHisto bytes = (registerRanks bytes).map histogram :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.redisHisto_eq bytes

/-- Strings with the same validated vector have the same histogram, whatever
their encodings. -/
theorem redisHisto_same_vector {a b : Bytes} (same : registerRanks a = registerRanks b) :
    redisHisto a = redisHisto b := by
  rw [redisHisto_eq, redisHisto_eq, same]

/-- A dense string keeps every 6-bit field, including ranks 52 to 63 that the
hash never produces. -/
theorem registerRanks_dense {bytes : Bytes} (valid : validHeader bytes = true)
    (dense : bytes[4]? = some 0) :
    registerRanks bytes =
      some (List.ofFn fun i : Fin 16384 => denseField (bytes.drop 16).toArray i.val) :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.registerRanks_dense valid dense

/-- Validated vectors have 16384 registers, all below 64. Sparse registers are at most 32. -/
theorem registerRanks_facts {bytes : Bytes} {ranks : List Nat}
    (h : registerRanks bytes = some ranks) :
    ranks.length = 16384 ∧ (∀ x ∈ ranks, x < 64) ∧ (bytes[4]? ≠ some 0 → ∀ x ∈ ranks, x ≤ 32) :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.registerRanks_facts h

/-- Conservation of the modeled histogram of every validated HLL string. -/
theorem registerRanks_conservation {bytes : Bytes} {ranks : List Nat}
    (h : registerRanks bytes = some ranks) :
    ((List.range 64).map (bucket ranks)).sum = 16384 ∧ (histogram ranks).toList.sum = 16384 :=
  conservation (registerRanks_facts h).1 (registerRanks_facts h).2.1

/-- A sparse string has no register outside the estimator's input domain. -/
theorem sparse_excluded {bytes : Bytes} {ranks : List Nat} (h : registerRanks bytes = some ranks)
    (sparse : bytes[4]? ≠ some 0) : excludedRegisters ranks = 0 :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.sparse_excluded h sparse

/-- PFADD's hash selects a register below 16384 and a rank from 1 to 51. -/
theorem registerUpdate_bounds (element : Bytes) :
    (registerUpdate element).1 < 16384 ∧
      1 ≤ (registerUpdate element).2 ∧ (registerUpdate element).2 ≤ hashRankMax :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.registerUpdate_bounds element

/-- `CountMerge`'s zero guard implies that every register is in bucket 0. -/
theorem validatedZero_histogram {bytes : Bytes} (zero : CountMerge.validatedZero bytes = true) :
    ∃ ranks, registerRanks bytes = some ranks ∧ bucket ranks 0 = 16384 ∧
      ∀ j, j ≠ 0 → bucket ranks j = 0 :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.validatedZero_histogram zero

/-! ## Joined registers -/

theorem join_getElem (a b : List Nat) (i : Nat) (h : i < (join a b).length) :
    (join a b)[i] = max (a[i]'(by simp [join] at h; omega)) (b[i]'(by simp [join] at h; omega)) :=
  List.getElem_zipWith ..

/-- Multi-key PFCOUNT and PFMERGE join exactly the validated vectors of the
keys, in order, starting from zero. -/
theorem joinedRanks_iff (store : Store) (keys : List Key) (ranks : List Nat) :
    joinedRanks store keys = some ranks ↔
      ∃ inputs, List.Forall₂ (Contributes store) keys inputs ∧
        ranks = inputs.foldl join (List.replicate 16384 0) :=
  Proofs.Servers.Redis.Data.HyperLogLog.Histogram.joinedRanks_iff store keys ranks

/-- Conservation of the modeled histogram of the joined vector that `hllRawRegHisto`
reads. The C accumulators `h0..h3` and the SIMD dense merge are not covered. -/
theorem joinedRanks_conservation {store : Store} {keys : List Key} {ranks : List Nat}
    (h : joinedRanks store keys = some ranks) :
    ((List.range 64).map (bucket ranks)).sum = 16384 ∧ (histogram ranks).toList.sum = 16384 :=
  conservation (Proofs.Servers.Redis.Data.HyperLogLog.Histogram.joinedRanks_facts h).1
    (Proofs.Servers.Redis.Data.HyperLogLog.Histogram.joinedRanks_facts h).2

end Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

end
