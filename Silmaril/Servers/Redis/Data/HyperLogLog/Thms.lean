module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Defs
import Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Guards

public section

namespace Silmaril.Servers.Redis.Data.HyperLogLog

/-- The string lookup error takes precedence over all HLL validation. -/
theorem pfadd_lookup_error (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (elements : List Bytes) {reason : Error} (lookup : store.getString key = .error reason) :
    step limits sparseMaxBytes store (.inr (.pfadd key elements)) = some (.error reason, store) :=
  Proofs.Servers.Redis.Data.HyperLogLog.pfadd_lookup_error limits sparseMaxBytes store key elements lookup

/-- A string with an invalid header gives the HLL type error, even for key-only PFADD. -/
theorem pfadd_invalid_header (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (elements : List Bytes) {bytes : Bytes} (lookup : store.getString key = .ok (some bytes))
    (invalid : validHeader bytes = false) :
    step limits sparseMaxBytes store (.inr (.pfadd key elements)) =
      some (.error .invalidHyperLogLogString, store) :=
  Proofs.Servers.Redis.Data.HyperLogLog.pfadd_invalid_header limits sparseMaxBytes store key elements lookup invalid

/-- Key-only PFADD on an existing HLL accepts the header without examining sparse opcodes. -/
theorem pfadd_key_only (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    {bytes : Bytes} (lookup : store.getString key = .ok (some bytes))
    (valid : validHeader bytes = true) :
    step limits sparseMaxBytes store (.inr (.pfadd key [])) = some (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.HyperLogLog.pfadd_key_only limits sparseMaxBytes store key lookup valid

/-- With a valid sparse header and elements to add, malformed sparse opcodes
leave the typed model without a transition. -/
theorem pfadd_corrupt_sparse (limits : Limits) (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (element : Bytes) (rest : List Bytes) {bytes : Bytes}
    (lookup : store.getString key = .ok (some bytes)) (valid : validHeader bytes = true)
    (sparse : bytes[4]? = some 1) (corrupt : validSparsePayload (bytes.drop 16) = false) :
    step limits sparseMaxBytes store (.inr (.pfadd key (element :: rest))) = none :=
  Proofs.Servers.Redis.Data.HyperLogLog.pfadd_corrupt_sparse
    limits sparseMaxBytes store key element rest lookup valid sparse corrupt

end Silmaril.Servers.Redis.Data.HyperLogLog
