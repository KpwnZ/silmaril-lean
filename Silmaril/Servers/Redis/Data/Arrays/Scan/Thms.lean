module

public import Silmaril.Servers.Redis.Data.Arrays.Scan.Defs
import Silmaril.Proofs.Servers.Redis.Data.Arrays.Scan.Basic

public section

namespace Silmaril.Servers.Redis.Data.Arrays

namespace Scan

/-! ## Legacy forms -/

/-- Every landed array form keeps its semantics: the same store, and the same reply with
errors wrapped in `Error.base`. -/
theorem step_base (store : Store) (command : Arrays.Command) :
    step store (.base command) =
      ((Arrays.step store command).1.mapError .base, (Arrays.step store command).2) := rfl

theorem step_base_ok (store : Store) (command : Arrays.Command) (reply : Reply) :
    (step store (.base command)).1 = .ok reply ↔ (Arrays.step store command).1 = .ok reply :=
  Proofs.Servers.Redis.Data.Arrays.Scan.step_base_ok store command reply

theorem step_base_error (store : Store) (command : Arrays.Command) (reason : Arrays.Error) :
    (step store (.base command)).1 = .error (.base reason) ↔
      (Arrays.step store command).1 = .error reason :=
  Proofs.Servers.Redis.Data.Arrays.Scan.step_base_error store command reason

/-- A landed form never reports a LIMIT error. -/
theorem step_base_error_base {store : Store} {command : Arrays.Command} {reason : Error}
    (h : (step store (.base command)).1 = .error reason) : ∃ base, reason = .base base :=
  Proofs.Servers.Redis.Data.Arrays.Scan.step_base_error_base h

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : step store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Arrays.Scan.error_preserves_store h

/-! ## ARSCAN never writes -/

/-- The store after ARSCAN is the store before it, whatever the reply or error. -/
theorem step_store (store : Store) (key : Key) (start stop : Int) (limit : Option Int) :
    (step store (.arscan key start stop limit)).2 = store := rfl

theorem step_arscan (store : Store) (key : Key) (start stop : Int) (limit : Option Int) :
    step store (.arscan key start stop limit) = (scan store key start stop limit, store) := rfl

/-- Every key, the scanned one included, keeps its value. -/
theorem step_other (store : Store) (key other : Key) (start stop : Int) (limit : Option Int) :
    (step store (.arscan key start stop limit)).2 other = store other := rfl

/-! ## Argument checks, before the key lookup -/

/-- Index conversion fails only with `invalidIndex`. -/
theorem parseIndex_error {value : Int} {reason : Arrays.Error}
    (h : parseIndex value = .error reason) : reason = .invalidIndex :=
  Proofs.Servers.Redis.Data.Arrays.Scan.parseIndex_error h

/-- Every index below `2^64 - 1` converts to itself. -/
theorem parseIndex_nat {index : Nat} (h : index < indexLimit) :
    parseIndex (index : Int) = .ok index :=
  Proofs.Servers.Redis.Data.Arrays.Scan.parseIndex_nat h

theorem checkLimit_some_eq_ok (count : Int) (remaining : Nat) :
    checkLimit (some count) = .ok (some remaining) ↔
      0 < count ∧ count < 2 ^ 63 ∧ remaining = count.toNat :=
  Proofs.Servers.Redis.Data.Arrays.Scan.checkLimit_some_eq_ok count remaining

/-- A LIMIT outside `long long` is `invalidInteger`, else a nonpositive one is
`limitNotPositive`. -/
theorem checkLimit_error {limit : Option Int} {reason : Error}
    (h : checkLimit limit = .error reason) :
    ∃ count, limit = some count ∧
      (reason = .invalidInteger ∧ (count < -(2 ^ 63) ∨ 2 ^ 63 ≤ count) ∨
        reason = .limitNotPositive ∧ -(2 ^ 63) ≤ count ∧ count ≤ 0) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.checkLimit_error h

/-- A bad `start` is the reply whatever `end`, LIMIT and the key are, missing and wrong-type
keys included. -/
theorem scan_start_error (store : Store) (key : Key) {start : Int} (stop : Int)
    (limit : Option Int) {reason : Arrays.Error} (h : parseIndex start = .error reason) :
    scan store key start stop limit = .error (.base reason) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.scan_start_error store key stop limit h

/-- Then a bad `end`, whatever LIMIT and the key are. -/
theorem scan_stop_error (store : Store) (key : Key) {start stop : Int} (limit : Option Int)
    {first : Nat} {reason : Arrays.Error} (hs : parseIndex start = .ok first)
    (h : parseIndex stop = .error reason) :
    scan store key start stop limit = .error (.base reason) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.scan_stop_error store key limit hs h

/-- Then a bad LIMIT, whatever the key is. -/
theorem scan_limit_error (store : Store) (key : Key) {start stop : Int} {limit : Option Int}
    {first last : Nat} {reason : Error} (hs : parseIndex start = .ok first)
    (ht : parseIndex stop = .ok last) (h : checkLimit limit = .error reason) :
    scan store key start stop limit = .error reason :=
  Proofs.Servers.Redis.Data.Arrays.Scan.scan_limit_error store key hs ht h

/-! ## The key lookup -/

/-- Once the arguments pass: an empty reply on a missing key, WRONGTYPE on a non-array value,
else the nested pairs of the traversal, cut by LIMIT. -/
theorem scan_ok_args {store : Store} {key : Key} {start stop : Int} {limit : Option Int}
    {first last : Nat} {remaining : Option Nat} (hs : parseIndex start = .ok first)
    (ht : parseIndex stop = .ok last) (hl : checkLimit limit = .ok remaining) :
    scan store key start stop limit =
      match store key with
      | none => .ok (.array [])
      | some (.array array) =>
        .ok (.array ((truncate remaining (window array first last)).map pairReply))
      | some _ => .error (.base .wrongType) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.scan_ok_args hs ht hl

/-! ## The traversal -/

/-- The traversal holds exactly the occupied pairs between the endpoints, both included. -/
theorem mem_window (array : SparseArray) (start stop : Nat) (entry : Nat × Bytes) :
    entry ∈ window array start stop ↔
      entry ∈ array.entries ∧ min start stop ≤ entry.1 ∧ entry.1 ≤ max start stop :=
  Proofs.Servers.Redis.Data.Arrays.Scan.mem_window array start stop entry

/-- The same pairs as ARGET reads: a pair is in the traversal exactly when its index is in
range and ARGET's slot read gives its bytes, empty bytes included. Holes give no pair. -/
theorem mem_window_iff_readSlot {array : SparseArray} (hv : Valid array) (start stop : Nat)
    (index : Nat) (value : Bytes) :
    (index, value) ∈ window array start stop ↔
      min start stop ≤ index ∧ index ≤ max start stop ∧
        execute.readSlot array index = .bulk value :=
  Proofs.Servers.Redis.Data.Arrays.Scan.mem_window_iff_readSlot hv start stop index value

theorem readSlot_eq_null_iff {array : SparseArray} (hv : Valid array) (index : Nat) :
    execute.readSlot array index = .null ↔ ∀ value, (index, value) ∉ array.entries :=
  Proofs.Servers.Redis.Data.Arrays.Scan.readSlot_eq_null_iff hv index

/-- On an array key, the landed ARGET at a convertible index is that slot read. -/
theorem arget_present {store : Store} {key : Key} {array : SparseArray}
    (present : store key = some (.array array)) {index : Nat} (h : index < indexLimit) :
    Arrays.step store (.arget key index) = (.ok (execute.readSlot array index), store) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.arget_present present h

theorem window_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) :
    (window array start stop).Pairwise (fun left right => left.1 < right.1) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.window_ascending hv h

theorem window_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) :
    (window array start stop).Pairwise (fun left right => right.1 < left.1) :=
  Proofs.Servers.Redis.Data.Arrays.Scan.window_descending hv h

/-- The traversal is the only strictly ascending list of exactly the occupied pairs in
`[start, stop]`. -/
theorem window_unique_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ start ≤ entry.1 ∧ entry.1 ≤ stop)
    (ordered : pairs.Pairwise (fun left right => left.1 < right.1)) :
    pairs = window array start stop :=
  Proofs.Servers.Redis.Data.Arrays.Scan.window_unique_ascending hv h members ordered

/-- For `stop < start`, it is the only strictly descending list of exactly the occupied pairs
in `[stop, start]`. -/
theorem window_unique_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ stop ≤ entry.1 ∧ entry.1 ≤ start)
    (ordered : pairs.Pairwise (fun left right => right.1 < left.1)) :
    pairs = window array start stop :=
  Proofs.Servers.Redis.Data.Arrays.Scan.window_unique_descending hv h members ordered

/-- Swapping distinct endpoints reverses the traversal. -/
theorem window_swap (array : SparseArray) {start stop : Nat} (h : start ≠ stop) :
    window array stop start = (window array start stop).reverse :=
  Proofs.Servers.Redis.Data.Arrays.Scan.window_swap array h

/-- From `0` to the largest index `2^64 - 2`, the traversal is the whole array. -/
theorem window_full {array : SparseArray} (hv : Valid array) :
    window array 0 (indexLimit - 1) = array.entries :=
  Proofs.Servers.Redis.Data.Arrays.Scan.window_full hv

/-! ## LIMIT -/

theorem truncate_prefix (limit : Option Nat) (pairs : List (Nat × Bytes)) :
    truncate limit pairs <+: pairs :=
  Proofs.Servers.Redis.Data.Arrays.Scan.truncate_prefix limit pairs

theorem truncate_length (count : Nat) (pairs : List (Nat × Bytes)) :
    (truncate (some count) pairs).length = min count pairs.length :=
  Proofs.Servers.Redis.Data.Arrays.Scan.truncate_length count pairs

theorem truncate_of_length_le {count : Nat} {pairs : List (Nat × Bytes)}
    (h : pairs.length ≤ count) : truncate (some count) pairs = pairs :=
  Proofs.Servers.Redis.Data.Arrays.Scan.truncate_of_length_le h

/-- A valid LIMIT keeps the first `count` pairs of the reply without LIMIT, and leaves every
error unchanged. -/
theorem scan_limit (store : Store) (key : Key) (start stop : Int) {count : Int}
    (pos : 0 < count) (fits : count < 2 ^ 63) :
    scan store key start stop (some count) =
      match scan store key start stop none with
      | .ok (.array pairs) => .ok (.array (pairs.take count.toNat))
      | other => other :=
  Proofs.Servers.Redis.Data.Arrays.Scan.scan_limit store key start stop pos fits

end Scan

end Silmaril.Servers.Redis.Data.Arrays

end
