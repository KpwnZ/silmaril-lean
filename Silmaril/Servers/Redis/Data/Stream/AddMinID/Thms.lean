module

public import Silmaril.Servers.Redis.Data.Stream.AddMinID.Defs
public import Silmaril.Servers.Redis.Data.Stream.AddMaxLen.Thms
public import Silmaril.Servers.Redis.Data.Stream.TrimMinID.Thms
import Silmaril.Proofs.Servers.Redis.Data.Stream.AddMinID.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream

/-! ## The appended and trimmed value -/

/-- Appending then trimming keeps the appended ID as the last-generated ID, at any cutoff. -/
theorem Value.appendTrimMinID_lastGenerated (value : Value) (entry : Entry) (cutoff : ID) :
    ((value.append entry).trimMinID cutoff).lastGenerated = entry.id := rfl

/-- A new entry at or above the cutoff stays, newest, after the old entries MINID keeps. -/
theorem Value.appendTrimMinID_keep (value : Value) (entry : Entry) {cutoff : ID}
    (keep : compare entry.id cutoff ≠ .lt) :
    (value.append entry).trimMinID cutoff =
      ⟨(value.trimMinID cutoff).entries ++ [entry], entry.id⟩ :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.appendTrim_keep value entry keep

/-- On a valid stream, a cutoff equal to the new ID keeps exactly the new entry. -/
theorem Value.appendTrimMinID_self {value : Value} {entry : Entry} (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) :
    (value.append entry).trimMinID entry.id = ⟨[entry], entry.id⟩ :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.appendTrim_self valid advance

/-- On a valid stream, a cutoff above the new ID leaves no entry and keeps the new ID. -/
theorem Value.appendTrimMinID_above {value : Value} {entry : Entry} (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) {cutoff : ID}
    (above : compare entry.id cutoff = .lt) :
    (value.append entry).trimMinID cutoff = ⟨[], entry.id⟩ :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.appendTrim_above valid advance above

/-- On a valid stream the new ID alone decides whether anything is left. -/
theorem Value.appendTrimMinID {value : Value} {entry : Entry} (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) (cutoff : ID) :
    (value.append entry).trimMinID cutoff =
      if compare entry.id cutoff = .lt then ⟨[], entry.id⟩
      else ⟨(value.trimMinID cutoff).entries ++ [entry], entry.id⟩ :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.appendTrim valid advance cutoff

namespace AddMinID

/-- Every landed stream form, XADD MAXLEN included, keeps its semantics. -/
theorem step_base (now : UInt64) (store : Store) (command : AddMaxLen.Command) :
    step now store (.base command) = AddMaxLen.step now store command := rfl

/-! ## Errors, in Redis order. The typed cutoff has no error of its own. -/

/-- `0-0` fails first, before the key lookup, so it creates nothing and ignores the type. -/
theorem step_zero (now : UInt64) (store : Store) (key : Key) (cutoff : ID) {entry : Entry}
    (zero : entry.id = ID.min) :
    step now store (.xaddMinID key cutoff entry) = (.error .streamZeroID, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_zero now store key cutoff zero

theorem step_wrongType (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {entry : Entry} {value : Data.Value} (nonzero : entry.id ≠ ID.min)
    (stored : store key = some value) (other : ∀ stream, value ≠ .stream stream) :
    step now store (.xaddMinID key cutoff entry) = (.error .wrongType, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_wrongType now cutoff nonzero stored other

theorem step_exhausted (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {entry : Entry} {value : Value} (nonzero : entry.id ≠ ID.min)
    (stored : store key = some (.stream value)) (full : value.lastGenerated = ID.max) :
    step now store (.xaddMinID key cutoff entry) = (.error .streamIDExhausted, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_exhausted now cutoff nonzero stored full

/-- An ID at or below the last-generated ID fails, even when it is above every live entry. -/
theorem step_notIncreasing (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {entry : Entry} {value : Value} (nonzero : entry.id ≠ ID.min)
    (stored : store key = some (.stream value)) (open_ : value.lastGenerated ≠ ID.max)
    (stale : compare value.lastGenerated entry.id ≠ .lt) :
    step now store (.xaddMinID key cutoff entry) = (.error .streamIDNotIncreasing, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_notIncreasing now cutoff nonzero stored open_
    stale

/-- Errors leave the store unchanged. -/
theorem error_preserves_store {now : UInt64} {store next : Store} {command : Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.error_preserves_store h

/-! ## Success -/

/-- A missing key becomes a stream with the new ID as its last-generated ID. -/
theorem step_missing (now : UInt64) {store : Store} {key : Key} (cutoff : ID) {entry : Entry}
    (nonzero : entry.id ≠ ID.min) (missing : store key = none) :
    step now store (.xaddMinID key cutoff entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((Value.empty.append entry).trimMinID cutoff)))) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_missing now cutoff nonzero missing

/-- On a stream, a new ID above the last-generated ID is appended and the prefix below the
cutoff is trimmed, in one step that replies with the appended ID. -/
theorem step_append (now : UInt64) {store : Store} {key : Key} (cutoff : ID) {entry : Entry}
    {value : Value} (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    step now store (.xaddMinID key cutoff entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((value.append entry).trimMinID cutoff)))) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_append now cutoff stored advance

/-- After a success the key holds a stream, never deleted, whose last-generated ID is the
appended ID, with the new entry newest when it is not below the cutoff. -/
theorem step_ok_key (now : UInt64) {store : Store} {key : Key} {cutoff : ID} {entry : Entry}
    {reply : Reply} (hok : (step now store (.xaddMinID key cutoff entry)).1 = .ok reply) :
    reply = entry.id.reply ∧ ∃ value,
      (step now store (.xaddMinID key cutoff entry)).2 key = some (.stream value) ∧
      value.lastGenerated = entry.id ∧
      (compare entry.id cutoff ≠ .lt → value.entries.getLast? = some entry) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_ok_key now hok

/-- With valid streams, a success leaves no entry when the new ID is below the cutoff, and
otherwise the old entries at or above the cutoff followed by the new one. -/
theorem step_ok_valid (now : UInt64) {store : Store} {key : Key} {cutoff : ID} {entry : Entry}
    {reply : Reply} (valid : Generated.StreamsValid store)
    (hok : (step now store (.xaddMinID key cutoff entry)).1 = .ok reply) :
    ∃ old, getStream store key = .ok old ∧
      (step now store (.xaddMinID key cutoff entry)).2 key =
        some (.stream (if compare entry.id cutoff = .lt then ⟨[], entry.id⟩
          else ⟨((old.getD .empty).trimMinID cutoff).entries ++ [entry], entry.id⟩)) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_ok_valid now valid hok

/-- No other key changes. -/
theorem step_other (now : UInt64) (store : Store) {key k : Key} (cutoff : ID) (entry : Entry)
    (hk : k ≠ key) : (step now store (.xaddMinID key cutoff entry)).2 k = store k :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_other now store cutoff entry hk

/-- The outcomes are exactly the four errors, in precedence order, and one success. -/
theorem step_cases (now : UInt64) (store : Store) (key : Key) (cutoff : ID) (entry : Entry) :
    (entry.id = ID.min ∧
      step now store (.xaddMinID key cutoff entry) = (.error .streamZeroID, store)) ∨
    (entry.id ≠ ID.min ∧ getStream store key = .error .wrongType ∧
      step now store (.xaddMinID key cutoff entry) = (.error .wrongType, store)) ∨
    (∃ value, entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated = ID.max ∧
      step now store (.xaddMinID key cutoff entry) = (.error .streamIDExhausted, store)) ∨
    (∃ value, entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated ≠ ID.max ∧ compare value.lastGenerated entry.id ≠ .lt ∧
      step now store (.xaddMinID key cutoff entry) = (.error .streamIDNotIncreasing, store)) ∨
    (∃ old, getStream store key = .ok old ∧
      compare (old.getD .empty).lastGenerated entry.id = .lt ∧
      step now store (.xaddMinID key cutoff entry) =
        (.ok entry.id.reply,
          store.write key (some (.stream (((old.getD .empty).append entry).trimMinID cutoff))))) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_cases now store key cutoff entry

/-! ## Cutoff equal to, and above, the new ID -/

/-- On a valid stream, a cutoff equal to the new ID leaves exactly the new entry. -/
theorem step_self (now : UInt64) {store : Store} {key : Key} {entry : Entry} {value : Value}
    (stored : store key = some (.stream value)) (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) :
    step now store (.xaddMinID key entry.id entry) =
      (.ok entry.id.reply, store.write key (some (.stream ⟨[entry], entry.id⟩))) := by
  rw [step_append _ _ stored advance, Value.appendTrimMinID_self valid advance]

/-- On a valid stream, a cutoff above the new ID replies with the appended ID and leaves the
key as an empty stream whose last-generated ID is the appended ID. -/
theorem step_above (now : UInt64) {store : Store} {key : Key} {cutoff : ID} {entry : Entry}
    {value : Value} (stored : store key = some (.stream value)) (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt)
    (above : compare entry.id cutoff = .lt) :
    step now store (.xaddMinID key cutoff entry) =
      (.ok entry.id.reply, store.write key (some (.stream ⟨[], entry.id⟩))) := by
  rw [step_append _ _ stored advance, Value.appendTrimMinID_above valid advance above]

/-! ## Compatibility -/

/-- The single step replies and fails exactly as the landed explicit XADD, and leaves the
store that the landed XTRIM MINID would leave after that XADD. The XTRIM reply and the
intermediate store are not observed. -/
theorem step_eq_xadd_xtrim (now : UInt64) (store : Store) (key : Key) (cutoff : ID)
    (entry : Entry) :
    step now store (.xaddMinID key cutoff entry) =
      match Stream.step store (.xadd key entry) with
      | (.ok reply, mid) => (.ok reply, (TrimMinID.step now mid (.xtrimMinID key cutoff)).2)
      | (.error reason, _) => (.error reason, store) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_eq_xadd_xtrim now store key cutoff entry

/-- `MINID 0-0` trims nothing: the step is the landed explicit XADD. -/
theorem step_min (now : UInt64) (store : Store) (key : Key) (entry : Entry) :
    step now store (.xaddMinID key ID.min entry) = Stream.step store (.xadd key entry) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_min now store key entry

/-- On a key holding a stream or nothing, with fewer than `2^63 - 1` entries, MINID is the
landed XADD MAXLEN whose count is the number of entries MINID keeps after the append. -/
theorem step_eq_addMaxLen (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    (entry : Entry) {old : Option Value} (found : getStream store key = .ok old)
    (bounded : (old.getD .empty).entries.length + 1 < 2 ^ 63) :
    step now store (.xaddMinID key cutoff entry) =
      AddMaxLen.step now store (.xaddMaxLen key
        (((old.getD .empty).append entry).entries.length -
          ((old.getD .empty).append entry).minIDRemoved cutoff) entry) :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_eq_addMaxLen now cutoff entry found bounded

/-- Every stream in the store stays valid. -/
theorem step_valid (now : UInt64) {store : Store} (key : Key) (cutoff : ID) (entry : Entry)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (step now store (.xaddMinID key cutoff entry)).2 :=
  Proofs.Servers.Redis.Data.Stream.AddMinID.step_valid now key cutoff entry valid

/-! ## Later XADD -/

/-- After a success, a generated XADD at `key` derives its candidate from the appended ID,
whether or not the cutoff kept the entry. -/
theorem step_ok_candidate (now later : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {entry : Entry} {reply : Reply}
    (hok : (step now store (.xaddMinID key cutoff entry)).1 = .ok reply)
    (spec : Generated.IDSpec) :
    Generated.candidate later
        (Generated.lastGenerated (step now store (.xaddMinID key cutoff entry)).2 key) spec =
      Generated.candidate later entry.id spec := by
  obtain ⟨-, value, stored, last, -⟩ := step_ok_key now hok
  simp [Generated.lastGenerated, stored, last]

/-- After a success, a later explicit XADD at or below the appended ID fails, even when a
cutoff above it removed every entry. -/
theorem step_ok_xadd_stale (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {entry later : Entry} {reply : Reply}
    (hok : (step now store (.xaddMinID key cutoff entry)).1 = .ok reply)
    (nonzero : later.id ≠ ID.min) (stale : compare entry.id later.id ≠ .lt) :
    let next := (step now store (.xaddMinID key cutoff entry)).2
    Stream.step next (.xadd key later) = (.error .streamIDExhausted, next) ∨
      Stream.step next (.xadd key later) = (.error .streamIDNotIncreasing, next) := by
  obtain ⟨-, value, stored, last, -⟩ := step_ok_key now hok
  exact AddMaxLen.xadd_after_stale stored nonzero (last ▸ stale)

/-- After a success, a later explicit XADD above the appended ID is accepted. -/
theorem step_ok_xadd_after (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {entry later : Entry} {reply : Reply}
    (hok : (step now store (.xaddMinID key cutoff entry)).1 = .ok reply)
    (advance : compare entry.id later.id = .lt) :
    ∃ value, (step now store (.xaddMinID key cutoff entry)).2 key = some (.stream value) ∧
      Stream.step (step now store (.xaddMinID key cutoff entry)).2 (.xadd key later) =
        (.ok later.id.reply, (step now store (.xaddMinID key cutoff entry)).2.write key
          (some (.stream (value.append later)))) := by
  obtain ⟨-, value, stored, last, -⟩ := step_ok_key now hok
  exact ⟨value, stored, AddMaxLen.xadd_after stored (last ▸ advance)⟩

end AddMinID

end Silmaril.Servers.Redis.Data.Stream
