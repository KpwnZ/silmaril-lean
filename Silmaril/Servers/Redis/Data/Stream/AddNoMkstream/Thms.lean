module

public import Silmaril.Servers.Redis.Data.Stream.AddNoMkstream.Defs
public import Silmaril.Servers.Redis.Data.Stream.AddMinID.Thms
import Silmaril.Proofs.Servers.Redis.Data.Stream.AddNoMkstream.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream

namespace AddNoMkstream

/-- Every landed stream form, plain NOMKSTREAM XADD included, keeps its semantics. -/
theorem step_base (now : UInt64) (store : Store) (command : AddMinID.Command) :
    step now store (.base command) = AddMinID.step now store command := rfl

/-! ## Checks before the key lookup -/

/-- The checks before the lookup are the MAXLEN count range, then `0-0`. -/
theorem precheck_eq (entry : Entry) (trim : Trim) :
    trim.precheck entry =
      match trim with
      | .maxLen count =>
        if count < 2 ^ 63 then
          if entry.id = ID.min then .error .streamZeroID else .ok ()
        else .error .invalidInteger
      | .minID _ => if entry.id = ID.min then .error .streamZeroID else .ok () :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.precheck_eq entry trim

theorem precheck_eq_ok (entry : Entry) (trim : Trim) :
    trim.precheck entry = .ok () ↔
      entry.id ≠ ID.min ∧ ∀ count, trim = .maxLen count → count < 2 ^ 63 :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.precheck_eq_ok entry trim

/-- A failed check before the lookup is the reply whatever the key holds, missing included,
and nothing is written. -/
theorem step_prelookup (now : UInt64) (store : Store) (key : Key) {trim : Trim}
    {entry : Entry} {reason : Error} (h : trim.precheck entry = .error reason) :
    step now store (.xaddNoMkstream key trim entry) = (.error reason, store) :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_prelookup now store key h

/-- A count at or above `2^63` fails first, whatever the ID and the key. -/
theorem step_range (now : UInt64) (store : Store) (key : Key) {count : Nat} (entry : Entry)
    (h : 2 ^ 63 ≤ count) :
    step now store (.xaddNoMkstream key (.maxLen count) entry) =
      (.error .invalidInteger, store) :=
  step_prelookup now store key (by rw [precheck_eq]; simp [Nat.not_lt.mpr h])

/-- `0-0` fails next, for either strategy, whatever the key holds. -/
theorem step_zero (now : UInt64) (store : Store) (key : Key) {trim : Trim} {entry : Entry}
    (h : ∀ count, trim = .maxLen count → count < 2 ^ 63) (zero : entry.id = ID.min) :
    step now store (.xaddNoMkstream key trim entry) = (.error .streamZeroID, store) :=
  step_prelookup now store key (by rw [precheck_eq]; cases trim <;> simp_all)

/-! ## The key lookup -/

/-- The whole step: on a missing key the checks before the lookup decide between an error
and a null reply, and nothing is written. On a present key it is the landed trimmed XADD. -/
theorem step_eq (now : UInt64) (store : Store) (key : Key) (trim : Trim) (entry : Entry) :
    step now store (.xaddNoMkstream key trim entry) =
      if (store key).isNone then
        match trim.precheck entry with
        | .error reason => (.error reason, store)
        | .ok () => (.ok .null, store)
      else AddMinID.step now store (trim.xadd key entry) :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_eq now store key trim entry

/-- A missing key replies null and creates nothing, once the checks before the lookup pass. -/
theorem step_missing (now : UInt64) {store : Store} {key : Key} {trim : Trim} {entry : Entry}
    (ok : trim.precheck entry = .ok ()) (missing : store key = none) :
    step now store (.xaddNoMkstream key trim entry) = (.ok .null, store) :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_missing now ok missing

/-- A missing key is never written, whatever the reply. -/
theorem step_missing_store (now : UInt64) {store : Store} {key : Key} (trim : Trim)
    (entry : Entry) (missing : store key = none) :
    (step now store (.xaddNoMkstream key trim entry)).2 = store :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_missing_store now trim entry missing

/-- The reply is null exactly when the checks pass and the key is missing. -/
theorem step_null_iff (now : UInt64) (store : Store) (key : Key) (trim : Trim)
    (entry : Entry) :
    (step now store (.xaddNoMkstream key trim entry)).1 = .ok .null ↔
      trim.precheck entry = .ok () ∧ store key = none :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_null_iff now store key trim entry

/-- On a present key the step is the landed trimmed XADD with the same strategy: its
errors, WRONGTYPE included, its reply and its store. -/
theorem step_present (now : UInt64) {store : Store} {key : Key} (trim : Trim) (entry : Entry)
    (present : (store key).isSome) :
    step now store (.xaddNoMkstream key trim entry) =
      AddMinID.step now store (trim.xadd key entry) :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_present now trim entry present

/-- A non-stream value fails with WRONGTYPE once the checks before the lookup pass. -/
theorem step_wrongType (now : UInt64) {store : Store} {key : Key} {trim : Trim}
    {entry : Entry} {value : Data.Value} (ok : trim.precheck entry = .ok ())
    (stored : store key = some value) (other : ∀ stream, value ≠ .stream stream) :
    step now store (.xaddNoMkstream key trim entry) = (.error .wrongType, store) :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_wrongType now ok stored other

/-- Errors leave the store unchanged. -/
theorem error_preserves_store {now : UInt64} {store next : Store} {command : Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.error_preserves_store h

/-- No other key changes. -/
theorem step_other (now : UInt64) (store : Store) {key k : Key} (trim : Trim) (entry : Entry)
    (hk : k ≠ key) : (step now store (.xaddNoMkstream key trim entry)).2 k = store k :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_other now store trim entry hk

/-- Every stream in the store stays valid. -/
theorem step_valid (now : UInt64) {store : Store} (key : Key) (trim : Trim) (entry : Entry)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (step now store (.xaddNoMkstream key trim entry)).2 :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_valid now key trim entry valid

/-! ## Success on a present stream -/

/-- A non-null success on a present key replies with the appended ID and leaves the key a
stream, never deleted, whose last-generated ID is the appended ID. -/
theorem step_ok_key (now : UInt64) {store : Store} {key : Key} {trim : Trim} {entry : Entry}
    {reply : Reply} (present : (store key).isSome)
    (hok : (step now store (.xaddNoMkstream key trim entry)).1 = .ok reply) :
    reply = entry.id.reply ∧ ∃ value,
      (step now store (.xaddNoMkstream key trim entry)).2 key = some (.stream value) ∧
      value.lastGenerated = entry.id := by
  rw [step_present now trim entry present] at hok ⊢
  exact Proofs.Servers.Redis.Data.Stream.AddNoMkstream.xadd_ok_reply now hok

/-- MAXLEN 0 on a present stream removes every entry and keeps the key and the appended ID. -/
theorem step_maxLen_zero (now : UInt64) {store : Store} {key : Key} {entry : Entry}
    {value : Value} (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    step now store (.xaddNoMkstream key (.maxLen 0) entry) =
      (.ok entry.id.reply, store.write key (some (.stream ⟨[], entry.id⟩))) := by
  rw [step_present now _ entry (by simp [stored]), Trim.xadd, AddMinID.step_base,
    AddMaxLen.step_append now (by decide) stored advance, Value.appendTrim_zero]

/-- On a valid present stream, a MINID cutoff above the new ID removes every entry and keeps
the key and the appended ID. -/
theorem step_minID_above (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {entry : Entry} {value : Value} (stored : store key = some (.stream value))
    (valid : value.Valid) (advance : compare value.lastGenerated entry.id = .lt)
    (above : compare entry.id cutoff = .lt) :
    step now store (.xaddNoMkstream key (.minID cutoff) entry) =
      (.ok entry.id.reply, store.write key (some (.stream ⟨[], entry.id⟩))) := by
  rw [step_present now _ entry (by simp [stored]), Trim.xadd,
    AddMinID.step_above now stored valid advance above]

/-! ## Later XADD -/

/-- After a success on a present key, a generated XADD derives its candidate from the
appended ID, even when the trim removed every entry. -/
theorem step_ok_candidate (now later : UInt64) {store : Store} {key : Key} {trim : Trim}
    {entry : Entry} {reply : Reply} (present : (store key).isSome)
    (hok : (step now store (.xaddNoMkstream key trim entry)).1 = .ok reply)
    (spec : Generated.IDSpec) :
    Generated.candidate later
        (Generated.lastGenerated (step now store (.xaddNoMkstream key trim entry)).2 key) spec =
      Generated.candidate later entry.id spec := by
  obtain ⟨-, value, stored, last⟩ := step_ok_key now present hok
  simp [Generated.lastGenerated, stored, last]

/-- After a success on a present key, a later explicit XADD at or below the appended ID
fails, even when the trim removed every entry. -/
theorem step_ok_xadd_stale (now : UInt64) {store : Store} {key : Key} {trim : Trim}
    {entry later : Entry} {reply : Reply} (present : (store key).isSome)
    (hok : (step now store (.xaddNoMkstream key trim entry)).1 = .ok reply)
    (nonzero : later.id ≠ ID.min) (stale : compare entry.id later.id ≠ .lt) :
    let next := (step now store (.xaddNoMkstream key trim entry)).2
    Stream.step next (.xadd key later) = (.error .streamIDExhausted, next) ∨
      Stream.step next (.xadd key later) = (.error .streamIDNotIncreasing, next) := by
  obtain ⟨-, value, stored, last⟩ := step_ok_key now present hok
  exact AddMaxLen.xadd_after_stale stored nonzero (last ▸ stale)

/-- After a success on a present key, a later NOMKSTREAM XADD with a trim sees the key, even
when the trim removed every entry: it is the landed trimmed XADD. -/
theorem step_ok_present (now later : UInt64) {store : Store} {key : Key} {trim trim' : Trim}
    {entry entry' : Entry} {reply : Reply} (present : (store key).isSome)
    (hok : (step now store (.xaddNoMkstream key trim entry)).1 = .ok reply) :
    let next := (step now store (.xaddNoMkstream key trim entry)).2
    step later next (.xaddNoMkstream key trim' entry') =
      AddMinID.step later next (trim'.xadd key entry') := by
  obtain ⟨-, value, stored, -⟩ := step_ok_key now present hok
  exact step_present later trim' entry' (by simp [stored])

/-! ## Legacy NOMKSTREAM -/

/-- `MINID 0-0` trims nothing: the step is the landed NOMKSTREAM explicit XADD. -/
theorem step_min (now : UInt64) (store : Store) (key : Key) (entry : Entry) :
    step now store (.xaddNoMkstream key (.minID ID.min) entry) =
      Stream.step store (.xadd key entry true) :=
  Proofs.Servers.Redis.Data.Stream.AddNoMkstream.step_min now store key entry

end AddNoMkstream

end Silmaril.Servers.Redis.Data.Stream
