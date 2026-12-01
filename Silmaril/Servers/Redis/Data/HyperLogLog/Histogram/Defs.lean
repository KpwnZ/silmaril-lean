module

public import Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs

/-!
# Redis OSS 8.12.0 HyperLogLog register histograms

The reference is Redis commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`,
`src/hyperloglog.c`: `hllDenseRegHisto`, `hllSparseRegHisto`, `hllRawRegHisto`
and the histogram consumer `hllCount`.

This shard covers the histogram that feeds the estimator. It does not model the
estimate. `registerRanks` is the validated register vector that `CountMerge` reads.
`redisHisto` follows the C loops: dense and raw registers each add one to their
bucket, and each sparse run adds its length to its value's bucket. `joinedRanks`
is the register-wise maximum that multi-key PFCOUNT passes to `hllRawRegHisto`.

Rank domain. A dense register holds any 6-bit value from 0 to 63, and Redis
keeps a dense string with ranks above 51 as it is. A sparse VAL opcode holds 1
to 32. Hashing produces ranks from 1 to 51 (`HLL_Q + 1`). Every validated
register is below 64, so all 16384 registers land in Redis's 64-entry `reghisto`.

Estimator input domain. `hllCount` reads only buckets 0 to 51: bucket 0 goes to
sigma, buckets 1 to 50 to the halving loop, and bucket 51 to tau through
`m - reghisto[51]`. Buckets 52 to 63 are excluded, so registers with those ranks
are dropped from the estimate. Only dense input can fill them.

Excluded here: floating-point evaluation of sigma, tau and the halving loop,
`llroundl` rounding, the `uint64_t` conversion, and nonzero uncached PFCOUNT.

The model is the single-accumulator, per-register specification of the C loops,
not the optimized C code. These C-refinement obligations remain open:
- the four-accumulator splits `h0..h3` in `hllRawRegHisto` and the unrolled path
  of `hllDenseRegHisto`, and their final merge into `reghisto`;
- the unrolled 16-register, 12-byte field extraction in `hllDenseRegHisto`,
  against the `HLL_DENSE_GET_REGISTER` window (`denseField`);
- the AVX2 and NEON paths of `hllMergeDense`, against the generic
  per-register `MAX` that `joinedRanks` follows.
Conservation bounds the modeled output buckets. It says nothing directly about
those accumulators.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

/-- Redis's `int reghisto[64]`. -/
abbrev Histo := Vector Nat 64

/-- Bucket `j` counts the registers equal to `j`. -/
def bucket (ranks : List Nat) (j : Nat) : Nat := ranks.countP (· == j)

/-- The counting histogram of a register vector. -/
def histogram (ranks : List Nat) : Histo := Vector.ofFn fun j => bucket ranks j.val

/-- One `reghisto[value] += count`. Values of 64 and above are dropped. Validated
registers never take them. -/
def bump (h : Histo) (value count : Nat) : Histo :=
  if hv : value < 64 then h.set value (h[value] + count) else h

/-- One increment per register, in index order, into a single histogram: the
specification of `hllRawRegHisto` and of the generic `hllDenseRegHisto` loop. The
optimized C paths spread the increments over four accumulators `h0..h3` and then
sum them. That split is not modeled. -/
def accumulate (h : Histo) (values : List Nat) : Histo :=
  values.foldl (fun h v => bump h v 1) h

/-- The largest rank the hash can produce, `HLL_Q + 1`. -/
def hashRankMax : Nat := 51

/-- The buckets `hllCount` reads, 0 through `HLL_Q + 1`. -/
def estimatorBuckets : List Nat := List.range (hashRankMax + 1)

/-- Registers whose bucket `hllCount` never reads. -/
def excludedRegisters (ranks : List Nat) : Nat := ranks.countP (hashRankMax < ·)

/-- The validated register vector of an HLL string, as `CountMerge` reads it:
a valid header, then either a dense payload or strictly valid sparse opcodes
spanning 16384 registers. Anything else gives `none`. -/
@[no_expose]
def registerRanks (bytes : Bytes) : Option (List Nat) :=
  if validHeader bytes then
    match (CountMerge.readRegisters bytes).run with
    | some (.ok registers) => some (CountMerge.ranksOf registers).toList
    | _ => none
  else none

/-- The 6-bit field `HLL_DENSE_GET_REGISTER` reads for register `i`. Byte
12288 is the SDS terminator, which reads as zero. -/
def denseField (payload : Array UInt8) (i : Nat) : Nat :=
  let window := payload[i * 6 / 8]!.toNat + 256 * (payload[i * 6 / 8 + 1]?.getD 0).toNat
  (window >>> (i * 6 % 8)) &&& 63

private def sparseRunHisto (h : Histo) (runs : List Run) : Histo :=
  runs.foldl (fun h run => bump h run.rank run.length) h

/-- The C histogram of a validated HLL string. Dense strings run the per-register
loop. Sparse strings add each run's length to its value's bucket: ZERO and XZERO
runs to bucket 0, VAL runs to their value. Unvalidated strings give `none`. -/
@[no_expose]
def redisHisto (bytes : Bytes) : Option Histo :=
  if !validHeader bytes then none
  else
    let payload := bytes.drop 16
    if bytes[4]? == some 0 then
      some (accumulate (Vector.replicate 64 0)
        (List.ofFn fun i : Fin registerCount => denseField payload.toArray i.val))
    else (sparseRunHisto (Vector.replicate 64 0)) <$> decodeSparse registerCount [] payload

/-- The joined registers of multi-key PFCOUNT and PFMERGE: start from zero, then
fold the validated registers of each present key with `max`. Missing keys count
as zero, and any validation failure gives `none`. -/
@[no_expose]
def joinedRanks (store : Store) (keys : List Key) : Option (List Nat) :=
  match (CountMerge.collect store CountMerge.Sketch.empty keys).run with
  | some (.ok union) => some union.ranks.toList
  | _ => none

/-- Register-wise maximum. -/
def join (a b : List Nat) : List Nat := List.zipWith max a b

/-- The registers a key contributes to a join: zero if missing, or the validated
registers of its string. -/
def Contributes (store : Store) (key : Key) (ranks : List Nat) : Prop :=
  (store.getString key = .ok none ∧ ranks = List.replicate 16384 0) ∨
    ∃ bytes, store.getString key = .ok (some bytes) ∧ registerRanks bytes = some ranks

end Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

end
