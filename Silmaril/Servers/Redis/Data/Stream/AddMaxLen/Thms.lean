module

public import Silmaril.Servers.Redis.Data.Stream.AddMaxLen.Defs
public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.AddMaxLen.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream

/-- Appending then trimming keeps the appended ID as the last-generated ID, at any count. -/
theorem Value.appendTrim_lastGenerated (value : Value) (entry : Entry) (maxlen : Nat) :
    ((value.append entry).trimMaxLen maxlen).lastGenerated = entry.id := rfl

/-- The kept entries are the newest `maxlen` of the old entries followed by the new one. -/
theorem Value.appendTrim_entries (value : Value) (entry : Entry) (maxlen : Nat) :
    ((value.append entry).trimMaxLen maxlen).entries =
      (value.entries ++ [entry]).drop (value.entries.length + 1 - maxlen) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.appendTrim_entries value entry maxlen

theorem Value.appendTrim_length (value : Value) (entry : Entry) (maxlen : Nat) :
    ((value.append entry).trimMaxLen maxlen).entries.length =
      min (value.entries.length + 1) maxlen :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.appendTrim_length value entry maxlen

/-- `MAXLEN 0` leaves an empty stream whose last-generated ID is the appended ID. -/
theorem Value.appendTrim_zero (value : Value) (entry : Entry) :
    (value.append entry).trimMaxLen 0 = ⟨[], entry.id⟩ :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.appendTrim_zero value entry

/-- A positive count keeps the appended entry as the newest one. -/
theorem Value.appendTrim_getLast (value : Value) (entry : Entry) {maxlen : Nat}
    (h : 0 < maxlen) : ((value.append entry).trimMaxLen maxlen).entries.getLast? = some entry :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.appendTrim_getLast value entry h

namespace AddMaxLen

/-- Every landed stream form keeps its semantics. -/
theorem step_base (now : UInt64) (store : Store) (command : TrimMinID.Command) :
    step now store (.base command) = TrimMinID.step now store command := rfl

/-! ## Errors, in Redis order -/

/-- A count above the signed 64-bit range fails first, whatever the ID and the key hold. -/
theorem step_range (now : UInt64) (store : Store) (key : Key) {maxlen : Nat} (entry : Entry)
    (h : 2 ^ 63 ≤ maxlen) :
    step now store (.xaddMaxLen key maxlen entry) = (.error .invalidInteger, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_range now store key entry h

/-- `0-0` fails next, before the key lookup, so it creates nothing and ignores the type. -/
theorem step_zero (now : UInt64) (store : Store) (key : Key) {maxlen : Nat} {entry : Entry}
    (h : maxlen < 2 ^ 63) (zero : entry.id = ID.min) :
    step now store (.xaddMaxLen key maxlen entry) = (.error .streamZeroID, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_zero now store key h zero

theorem step_wrongType (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {value : Data.Value} (h : maxlen < 2 ^ 63) (nonzero : entry.id ≠ ID.min)
    (stored : store key = some value) (other : ∀ stream, value ≠ .stream stream) :
    step now store (.xaddMaxLen key maxlen entry) = (.error .wrongType, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_wrongType now h nonzero stored other

theorem step_exhausted (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {value : Value} (h : maxlen < 2 ^ 63) (nonzero : entry.id ≠ ID.min)
    (stored : store key = some (.stream value)) (full : value.lastGenerated = ID.max) :
    step now store (.xaddMaxLen key maxlen entry) = (.error .streamIDExhausted, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_exhausted now h nonzero stored full

/-- An ID at or below the last-generated ID fails, even when it is above every live entry. -/
theorem step_notIncreasing (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {value : Value} (h : maxlen < 2 ^ 63) (nonzero : entry.id ≠ ID.min)
    (stored : store key = some (.stream value)) (open_ : value.lastGenerated ≠ ID.max)
    (stale : compare value.lastGenerated entry.id ≠ .lt) :
    step now store (.xaddMaxLen key maxlen entry) = (.error .streamIDNotIncreasing, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_notIncreasing now h nonzero stored open_ stale

/-- Errors leave the store unchanged. -/
theorem error_preserves_store {now : UInt64} {store next : Store} {command : Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.error_preserves_store h

/-! ## Success -/

/-- A missing key becomes a stream holding at most the new entry, with the new ID as its
last-generated ID. -/
theorem step_missing (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    (h : maxlen < 2 ^ 63) (nonzero : entry.id ≠ ID.min) (missing : store key = none) :
    step now store (.xaddMaxLen key maxlen entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((Value.empty.append entry).trimMaxLen maxlen)))) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_missing now h nonzero missing

/-- On a stream, a new ID above the last-generated ID is appended and the oldest entries are
trimmed, in one step that replies with the appended ID. -/
theorem step_append (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    {value : Value} (h : maxlen < 2 ^ 63) (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    step now store (.xaddMaxLen key maxlen entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((value.append entry).trimMaxLen maxlen)))) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_append now h stored advance

/-- After a success the key holds a stream, never deleted, whose last-generated ID is the
appended ID, with at most `maxlen` entries and the new entry newest when `maxlen > 0`. -/
theorem step_ok_key (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    {reply : Reply} (hok : (step now store (.xaddMaxLen key maxlen entry)).1 = .ok reply) :
    reply = entry.id.reply ∧ ∃ value,
      (step now store (.xaddMaxLen key maxlen entry)).2 key = some (.stream value) ∧
      value.lastGenerated = entry.id ∧ value.entries.length ≤ maxlen ∧
      (0 < maxlen → value.entries.getLast? = some entry) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_ok_key now hok

/-- No other key changes. -/
theorem step_other (now : UInt64) (store : Store) {key k : Key} (maxlen : Nat) (entry : Entry)
    (hk : k ≠ key) : (step now store (.xaddMaxLen key maxlen entry)).2 k = store k :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_other now store maxlen entry hk

/-- The outcomes are exactly the five errors, in precedence order, and one success. -/
theorem step_cases (now : UInt64) (store : Store) (key : Key) (maxlen : Nat) (entry : Entry) :
    (2 ^ 63 ≤ maxlen ∧
      step now store (.xaddMaxLen key maxlen entry) = (.error .invalidInteger, store)) ∨
    (maxlen < 2 ^ 63 ∧ entry.id = ID.min ∧
      step now store (.xaddMaxLen key maxlen entry) = (.error .streamZeroID, store)) ∨
    (maxlen < 2 ^ 63 ∧ entry.id ≠ ID.min ∧ getStream store key = .error .wrongType ∧
      step now store (.xaddMaxLen key maxlen entry) = (.error .wrongType, store)) ∨
    (∃ value, maxlen < 2 ^ 63 ∧ entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated = ID.max ∧
      step now store (.xaddMaxLen key maxlen entry) = (.error .streamIDExhausted, store)) ∨
    (∃ value, maxlen < 2 ^ 63 ∧ entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated ≠ ID.max ∧ compare value.lastGenerated entry.id ≠ .lt ∧
      step now store (.xaddMaxLen key maxlen entry) = (.error .streamIDNotIncreasing, store)) ∨
    (∃ old, maxlen < 2 ^ 63 ∧ getStream store key = .ok old ∧
      compare (old.getD .empty).lastGenerated entry.id = .lt ∧
      step now store (.xaddMaxLen key maxlen entry) =
        (.ok entry.id.reply,
          store.write key (some (.stream (((old.getD .empty).append entry).trimMaxLen maxlen))))) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_cases now store key maxlen entry

/-! ## Compatibility -/

/-- In the count range, the single step replies and fails exactly as the landed explicit
XADD, and leaves the store that the landed XTRIM MAXLEN would leave after that XADD. The
XTRIM reply and the intermediate store are not observed. -/
theorem step_eq_xadd_xtrim (now : UInt64) (store : Store) (key : Key) {maxlen : Nat}
    (entry : Entry) (h : maxlen < 2 ^ 63) :
    step now store (.xaddMaxLen key maxlen entry) =
      match Stream.step store (.xadd key entry) with
      | (.ok reply, mid) => (.ok reply, (Trim.step now mid (.xtrimMaxLen key maxlen)).2)
      | (.error reason, _) => (.error reason, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_eq_xadd_xtrim now store key entry h

/-- Every stream in the store stays valid. -/
theorem step_valid (now : UInt64) {store : Store} (key : Key) (maxlen : Nat) (entry : Entry)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (step now store (.xaddMaxLen key maxlen entry)).2 :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.step_valid now key maxlen entry valid

/-! ## Later XADD -/

/-- After a success, a generated XADD at `key` derives its candidate from the appended ID,
whether or not the trim kept the entry. -/
theorem step_ok_candidate (now later : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {reply : Reply}
    (hok : (step now store (.xaddMaxLen key maxlen entry)).1 = .ok reply)
    (spec : Generated.IDSpec) :
    Generated.candidate later
        (Generated.lastGenerated (step now store (.xaddMaxLen key maxlen entry)).2 key) spec =
      Generated.candidate later entry.id spec := by
  obtain ⟨-, value, stored, last, -⟩ := step_ok_key now hok
  simp [Generated.lastGenerated, stored, last]

/-- A later explicit XADD on a stream checks against its stored last-generated ID. -/
theorem xadd_after {store : Store} {key : Key} {value : Value} {entry : Entry}
    (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    Stream.step store (.xadd key entry) =
      (.ok entry.id.reply, store.write key (some (.stream (value.append entry)))) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.xadd_after stored advance

/-- A later explicit XADD at or below the stored last-generated ID fails, even when the
trim removed every entry at or above it. -/
theorem xadd_after_stale {store : Store} {key : Key} {value : Value} {entry : Entry}
    (stored : store key = some (.stream value)) (nonzero : entry.id ≠ ID.min)
    (stale : compare value.lastGenerated entry.id ≠ .lt) :
    Stream.step store (.xadd key entry) = (.error .streamIDExhausted, store) ∨
      Stream.step store (.xadd key entry) = (.error .streamIDNotIncreasing, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMaxLen.xadd_after_stale stored nonzero stale

end AddMaxLen

end Silmaril.Servers.Redis.Data.Stream
