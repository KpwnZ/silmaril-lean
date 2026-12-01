module

public import Silmaril.Servers.Redis.Data.Stream.TrimMinID.Defs
public import Silmaril.Servers.Redis.Data.Stream.Trim.Thms
import Silmaril.Proofs.Servers.Redis.Data.Stream.TrimMinID.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream

/-! ## The trimmed value -/

/-- Trimming keeps the last-generated ID, so later XADD derives and checks IDs as before. -/
theorem Value.trimMinID_lastGenerated (value : Value) (cutoff : ID) :
    (value.trimMinID cutoff).lastGenerated = value.lastGenerated := rfl

/-- The removed entries are a prefix, all strictly below the cutoff, and the kept entries
stay in order. -/
theorem Value.trimMinID_split (value : Value) (cutoff : ID) :
    value.entries.takeWhile (·.id.below cutoff) ++ (value.trimMinID cutoff).entries =
      value.entries :=
  List.takeWhile_append_dropWhile

theorem Value.below_of_mem_removed {value : Value} {cutoff : ID} {entry : Entry}
    (h : entry ∈ value.entries.takeWhile (·.id.below cutoff)) :
    compare entry.id cutoff = .lt := by
  simpa [ID.below] using List.all_eq_true.mp List.all_takeWhile entry h

/-- On a valid stream, MINID keeps exactly the entries at or above the cutoff: every entry
strictly below it goes, and an entry equal to it stays. -/
theorem Value.mem_trimMinID {value : Value} (h : value.Valid) (cutoff : ID) (entry : Entry) :
    entry ∈ (value.trimMinID cutoff).entries ↔
      entry ∈ value.entries ∧ compare entry.id cutoff ≠ .lt :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.mem_trimMinID h cutoff entry

theorem Value.trimMinID_eq_filter {value : Value} (h : value.Valid) (cutoff : ID) :
    (value.trimMinID cutoff).entries = value.entries.filter (fun e => !e.id.below cutoff) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.trimMinID_eq_filter h cutoff

/-- The count is the length of the removed prefix. -/
theorem Value.minIDRemoved_eq_takeWhile (value : Value) (cutoff : ID) :
    value.minIDRemoved cutoff = (value.entries.takeWhile (·.id.below cutoff)).length :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.minIDRemoved_eq_takeWhile value cutoff

/-- On a valid stream, the count is the number of live entries strictly below the cutoff. -/
theorem Value.minIDRemoved_eq_countP {value : Value} (h : value.Valid) (cutoff : ID) :
    value.minIDRemoved cutoff = value.entries.countP (·.id.below cutoff) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.minIDRemoved_eq_countP h cutoff

/-- MINID is the MAXLEN trim that keeps the entries it does not remove. -/
theorem Value.trimMinID_eq_trimMaxLen (value : Value) (cutoff : ID) :
    value.trimMinID cutoff =
      value.trimMaxLen (value.entries.length - value.minIDRemoved cutoff) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.trimMinID_eq_trimMaxLen value cutoff

/-- `MINID 0-0` removes nothing: no ID is below `0-0`. -/
theorem Value.trimMinID_min (value : Value) : value.trimMinID ID.min = value :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.trimMinID_min value

/-- A stream with no live entry below the cutoff is unchanged. -/
theorem Value.trimMinID_of_not_below {value : Value} {cutoff : ID}
    (h : ∀ entry ∈ value.entries, compare entry.id cutoff ≠ .lt) :
    value.trimMinID cutoff = value :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.trimMinID_of_not_below h

/-- A cutoff above the last-generated ID empties a valid stream and keeps that ID. -/
theorem Value.trimMinID_of_lastGenerated_lt {value : Value} (h : value.Valid) {cutoff : ID}
    (above : compare value.lastGenerated cutoff = .lt) :
    value.trimMinID cutoff = ⟨[], value.lastGenerated⟩ :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.trimMinID_of_lastGenerated_lt h above

theorem Value.valid_trimMinID {value : Value} (h : value.Valid) (cutoff : ID) :
    (value.trimMinID cutoff).Valid :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.valid_trimMinID h cutoff

namespace TrimMinID

/-! ## Steps -/

/-- Exact MAXLEN, generated-ID and explicit-ID stream commands keep their landed semantics. -/
theorem step_base (now : UInt64) (store : Store) (command : Trim.Command) :
    step now store (.base command) = Trim.step now store command := rfl

/-- A missing key replies 0 and creates nothing. The cutoff has no range check. -/
theorem step_xtrim_missing (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    (missing : store key = none) :
    step now store (.xtrimMinID key cutoff) = (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_missing now cutoff missing

/-- Other types reply WRONGTYPE. -/
theorem step_xtrim_wrongType (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {value : Data.Value} (stored : store key = some value)
    (other : ∀ stream, value ≠ .stream stream) :
    step now store (.xtrimMinID key cutoff) = (.error .wrongType, store) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_wrongType now cutoff stored other

/-- A stream whose oldest live entry is not below the cutoff replies 0 and is not
written. -/
theorem step_xtrim_noop (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {value : Value} (stored : store key = some (.stream value))
    (none_removed : value.minIDRemoved cutoff = 0) :
    step now store (.xtrimMinID key cutoff) = (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_noop now stored none_removed

/-- Otherwise the prefix below the cutoff goes. The reply is its length, and the key stays
a stream, possibly empty. -/
theorem step_xtrim (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {value : Value} (stored : store key = some (.stream value))
    (some_removed : 0 < value.minIDRemoved cutoff) :
    step now store (.xtrimMinID key cutoff) =
      (.ok (.integer (value.minIDRemoved cutoff : Nat)),
        store.write key (some (.stream (value.trimMinID cutoff)))) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_trim now stored some_removed

/-- XTRIM MINID has exactly these outcomes: WRONGTYPE, a 0 reply without a write, or a trim
that removes at least one entry. -/
theorem step_xtrim_cases (now : UInt64) (store : Store) (key : Key) (cutoff : ID) :
    step now store (.xtrimMinID key cutoff) = (.error .wrongType, store) ∨
    step now store (.xtrimMinID key cutoff) = (.ok (.integer 0), store) ∨
    ∃ value, store key = some (.stream value) ∧ 0 < value.minIDRemoved cutoff ∧
      step now store (.xtrimMinID key cutoff) =
        (.ok (.integer (value.minIDRemoved cutoff : Nat)),
          store.write key (some (.stream (value.trimMinID cutoff)))) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_cases now store key cutoff

/-- The typed command can only fail with WRONGTYPE. Malformed ID tokens fail in the byte
parser, which is not modeled. -/
theorem step_xtrim_error {now : UInt64} {store next : Store} {key : Key} {cutoff : ID}
    {reason : Error} (h : step now store (.xtrimMinID key cutoff) = (.error reason, next)) :
    reason = .wrongType :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_error_wrongType h

/-- On a stream below the signed 64-bit count range, MINID is the exact MAXLEN step that
keeps the same retained suffix `value.trimMinID cutoff`, reply and store alike, for any entry
list. Only on a `Value.Valid` stream is that suffix precisely the entries at or above the
cutoff. -/
theorem step_xtrim_eq_maxLen (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {value : Value} (stored : store key = some (.stream value))
    (bounded : value.entries.length < 2 ^ 63) :
    step now store (.xtrimMinID key cutoff) =
      Trim.step now store
        (.xtrimMaxLen key (value.entries.length - value.minIDRemoved cutoff)) :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_eq_maxLen now stored bounded

/-- XTRIM MINID changes no key's last-generated ID. -/
theorem step_xtrim_lastGenerated (now : UInt64) (store : Store) (key : Key) (cutoff : ID)
    (k : Key) :
    Generated.lastGenerated (step now store (.xtrimMinID key cutoff)).2 k =
      Generated.lastGenerated store k :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_lastGenerated now store key cutoff k

/-- After XTRIM MINID, a generated XADD derives the same candidate ID it would have derived
without the trim, even when the cutoff is above the last-generated ID. -/
theorem step_xtrim_candidate (now later : UInt64) (store : Store) (key : Key) (cutoff : ID)
    (k : Key) (spec : Generated.IDSpec) :
    Generated.candidate later
        (Generated.lastGenerated (step now store (.xtrimMinID key cutoff)).2 k) spec =
      Generated.candidate later (Generated.lastGenerated store k) spec := by
  rw [step_xtrim_lastGenerated]

/-- XTRIM MINID keeps every stream in the store valid. -/
theorem step_xtrim_valid (now : UInt64) {store : Store} (key : Key) (cutoff : ID)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (step now store (.xtrimMinID key cutoff)).2 :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.step_valid now key cutoff valid

/-- Errors leave the store unchanged. -/
theorem error_preserves_store {now : UInt64} {store next : Store} {command : Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Stream.TrimMinID.error_preserves_store h

end TrimMinID

end Silmaril.Servers.Redis.Data.Stream
