module

public import Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs
import Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.Observations

public section

namespace Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge

open Silmaril.Servers.Redis.Data (Reply Store)

/-- Every admitted handler error preserves all logical key/value bytes. -/
theorem error_preserves_store (sparseMaxBytes : Nat) (store after : Store)
    (command : Command) (reason : Error)
    (h : step sparseMaxBytes store command = some (.error reason, after)) : after = store :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.error_preserves_store
    sparseMaxBytes store after command reason h

/-- A missing single key reads as zero without a write. -/
theorem pfcount_missing (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (missing : store.getString key = .ok none) :
    step sparseMaxBytes store (.pfcount key []) = some (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfcount_missing
    sparseMaxBytes store key missing

/-- A valid cached count bypasses payload validation and leaves the bytes alone. -/
theorem pfcount_cache_hit (sparseMaxBytes : Nat) (store : Store) (key : Key)
    {bytes : Bytes} {card : UInt64} (lookup : store.getString key = .ok (some bytes))
    (valid : validHeader bytes = true) (cached : cachedCardinality bytes = some card) :
    step sparseMaxBytes store (.pfcount key []) = some (.ok (.integer (Int.ofNat card.toNat)), store) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfcount_cache_hit
    sparseMaxBytes store key lookup valid cached

/-- An uncached zero sketch rewrites the eight count bytes at just the queried key. -/
theorem pfcount_zero_cache_fill (sparseMaxBytes : Nat) (store : Store) (key : Key)
    {bytes : Bytes} (lookup : store.getString key = .ok (some bytes))
    (valid : validHeader bytes = true) (uncached : cachedCardinality bytes = none)
    (zero : validatedZero bytes = true) :
    step sparseMaxBytes store (.pfcount key []) =
      some (.ok (.integer 0), store.setString key (writeZeroCache bytes)) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfcount_zero_cache_fill
    sparseMaxBytes store key lookup valid uncached zero

/-- Multi-key counts can return zero or an error. They always preserve the store. -/
theorem pfcount_many_result (sparseMaxBytes : Nat) (store after : Store)
    (key next : Key) (more : List Key) (reply : Response)
    (h : step sparseMaxBytes store (.pfcount key (next :: more)) = some (reply, after)) :
    after = store ∧ (reply = .ok (.integer 0) ∨ ∃ reason, reply = .error reason) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfcount_many_result
    sparseMaxBytes store after key next more reply h

/-- An all-missing multi-key count returns zero without creating any keys. -/
theorem pfcount_many_missing (sparseMaxBytes : Nat) (store : Store) (key next : Key)
    (more : List Key) (missing : ∀ k ∈ key :: next :: more, store.getString k = .ok none) :
    step sparseMaxBytes store (.pfcount key (next :: more)) = some (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfcount_many_missing
    sparseMaxBytes store key next more missing

/-- Every successful merge replies OK and writes a string only at the destination. -/
theorem pfmerge_writes_destination (sparseMaxBytes : Nat) (store after : Store)
    (destination : Key) (sources : List Key) (reply : Reply)
    (h : step sparseMaxBytes store (.pfmerge destination sources) = some (.ok reply, after)) :
    reply = .ok ∧ ∃ bytes, after = store.setString destination bytes :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfmerge_writes_destination
    sparseMaxBytes store after destination sources reply h

/-- An all-missing merge creates an empty sparse HLL with an invalidated cache. -/
theorem pfmerge_all_missing (sparseMaxBytes : Nat) (store : Store)
    (destination : Key) (sources : List Key)
    (missing : ∀ k ∈ destination :: sources, store.getString k = .ok none) :
    step sparseMaxBytes store (.pfmerge destination sources) = some (.ok .ok,
      store.setString destination ([72, 89, 76, 76, 1] ++ List.replicate 10 0 ++ [128, 127, 255])) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfmerge_all_missing
    sparseMaxBytes store destination sources missing

/-- Adjacent repetitions of a source are idempotent, including in the presence of errors. -/
theorem pfmerge_duplicate_source (sparseMaxBytes : Nat) (store : Store)
    (destination key : Key) (before rest : List Key) :
    step sparseMaxBytes store (.pfmerge destination (before ++ key :: key :: rest)) =
      step sparseMaxBytes store (.pfmerge destination (before ++ key :: rest)) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfmerge_duplicate_source
    sparseMaxBytes store destination key before rest

/-- The destination already contributes to the union before the source scan. -/
theorem pfmerge_destination_alias (sparseMaxBytes : Nat) (store : Store)
    (destination : Key) (sources : List Key) :
    step sparseMaxBytes store (.pfmerge destination (destination :: sources)) =
      step sparseMaxBytes store (.pfmerge destination sources) :=
  Proofs.Servers.Redis.Data.HyperLogLog.CountMerge.pfmerge_destination_alias
    sparseMaxBytes store destination sources

end Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge
