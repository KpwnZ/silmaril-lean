module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.HyperLogLog

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Error Limits Store)
open Silmaril.Servers.Redis.Data.HyperLogLog

theorem pfadd_lookup_error (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (elements : List Bytes) {reason : Error} (lookup : store.getString key = .error reason) :
    step limits sparseMaxBytes store (.inr (.pfadd key elements)) = some (.error reason, store) := by
  simp [step, pfadd, lookup]

theorem pfadd_invalid_header (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (elements : List Bytes) {bytes : Bytes} (lookup : store.getString key = .ok (some bytes))
    (invalid : validHeader bytes = false) :
    step limits sparseMaxBytes store (.inr (.pfadd key elements)) =
      some (.error .invalidHyperLogLogString, store) := by
  simp [step, pfadd, lookup, invalid]

theorem pfadd_key_only (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    {bytes : Bytes} (lookup : store.getString key = .ok (some bytes)) (valid : validHeader bytes = true) :
    step limits sparseMaxBytes store (.inr (.pfadd key [])) = some (.ok (.integer 0), store) := by
  simp [step, pfadd, lookup, valid]

theorem pfadd_corrupt_sparse (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (element : Bytes) (rest : List Bytes) {bytes : Bytes}
    (lookup : store.getString key = .ok (some bytes)) (valid : validHeader bytes = true)
    (sparse : bytes[4]? = some 1) (corrupt : validSparsePayload (bytes.drop 16) = false) :
    step limits sparseMaxBytes store (.inr (.pfadd key (element :: rest))) = none := by
  have bad : decodeSparse registerCount [] (bytes.drop headerBytes) = none := by
    simpa [validSparsePayload, headerBytes] using corrupt
  simp [step, pfadd, lookup, valid, sparse, bad]

end Silmaril.Proofs.Servers.Redis.Data.HyperLogLog
