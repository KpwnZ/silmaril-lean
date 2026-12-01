module

public import Silmaril.Servers.Redis.Data.Stream.Trim.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Trim.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream

/-- Trimming keeps the last-generated ID, so later XADD derives and checks IDs as before. -/
theorem Value.trimMaxLen_lastGenerated (value : Value) (maxlen : Nat) :
    (value.trimMaxLen maxlen).lastGenerated = value.lastGenerated := rfl

/-- At most `maxlen` entries remain. -/
theorem Value.trimMaxLen_length (value : Value) (maxlen : Nat) :
    (value.trimMaxLen maxlen).entries.length = min value.entries.length maxlen :=
  Proofs.Servers.Redis.Data.Stream.Trim.trimMaxLen_length value maxlen

/-- The removed entries are the oldest ones. The kept entries stay in order. -/
theorem Value.trimMaxLen_split (value : Value) (maxlen : Nat) :
    value.entries.take (value.entries.length - maxlen) ++ (value.trimMaxLen maxlen).entries =
      value.entries :=
  List.take_append_drop _ _

/-- A stream at or below `maxlen` is unchanged. -/
theorem Value.trimMaxLen_of_le {value : Value} {maxlen : Nat}
    (h : value.entries.length ≤ maxlen) : value.trimMaxLen maxlen = value :=
  Proofs.Servers.Redis.Data.Stream.Trim.trimMaxLen_of_le h

/-- `MAXLEN 0` leaves an empty stream with the same last-generated ID. -/
theorem Value.trimMaxLen_zero (value : Value) :
    value.trimMaxLen 0 = ⟨[], value.lastGenerated⟩ := by
  simp [Value.trimMaxLen]

theorem Value.valid_trimMaxLen {value : Value} (h : value.Valid) (maxlen : Nat) :
    (value.trimMaxLen maxlen).Valid :=
  Proofs.Servers.Redis.Data.Stream.Trim.valid_trimMaxLen h maxlen

namespace Trim

/-- Generated-ID and explicit-ID stream commands keep their landed semantics. -/
theorem step_base (now : UInt64) (store : Store) (command : Generated.Command) :
    step now store (.base command) = Generated.step now store command := rfl

/-- A count above the signed 64-bit range fails before the key lookup, whatever the type. -/
theorem step_xtrim_range (now : UInt64) (store : Store) (key : Key) {maxlen : Nat}
    (h : 2 ^ 63 ≤ maxlen) :
    step now store (.xtrimMaxLen key maxlen) = (.error .invalidInteger, store) :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_range now store key h

/-- A missing key replies 0 and creates nothing. -/
theorem step_xtrim_missing (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    (h : maxlen < 2 ^ 63) (missing : store key = none) :
    step now store (.xtrimMaxLen key maxlen) = (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_missing now h missing

/-- Other types reply WRONGTYPE. -/
theorem step_xtrim_wrongType (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {value : Data.Value} (h : maxlen < 2 ^ 63) (stored : store key = some value)
    (other : ∀ stream, value ≠ .stream stream) :
    step now store (.xtrimMaxLen key maxlen) = (.error .wrongType, store) :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_wrongType now h stored other

/-- A stream with at most `maxlen` entries replies 0 and is not written. -/
theorem step_xtrim_noop (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {value : Value} (h : maxlen < 2 ^ 63) (stored : store key = some (.stream value))
    (short : value.entries.length ≤ maxlen) :
    step now store (.xtrimMaxLen key maxlen) = (.ok (.integer 0), store) :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_noop now h stored short

/-- A longer stream loses its oldest entries. The reply is the number removed, and the key
stays a stream, possibly empty. -/
theorem step_xtrim (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {value : Value} (h : maxlen < 2 ^ 63) (stored : store key = some (.stream value))
    (long : maxlen < value.entries.length) :
    step now store (.xtrimMaxLen key maxlen) =
      (.ok (.integer (value.entries.length - maxlen : Nat)),
        store.write key (some (.stream (value.trimMaxLen maxlen)))) :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim now h stored long

/-- XTRIM has exactly these outcomes: range error, WRONGTYPE, a 0 reply without a write,
or a trim of a longer stream. -/
theorem step_xtrim_cases (now : UInt64) (store : Store) (key : Key) (maxlen : Nat) :
    step now store (.xtrimMaxLen key maxlen) = (.error .invalidInteger, store) ∨
    step now store (.xtrimMaxLen key maxlen) = (.error .wrongType, store) ∨
    step now store (.xtrimMaxLen key maxlen) = (.ok (.integer 0), store) ∨
    ∃ value, store key = some (.stream value) ∧ maxlen < value.entries.length ∧
      step now store (.xtrimMaxLen key maxlen) =
        (.ok (.integer (value.entries.length - maxlen : Nat)),
          store.write key (some (.stream (value.trimMaxLen maxlen)))) :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_cases now store key maxlen

/-- XTRIM changes no key's last-generated ID, so later generated XADD derives the same ID
as it would have without the trim. -/
theorem step_xtrim_lastGenerated (now : UInt64) (store : Store) (key : Key) (maxlen : Nat)
    (k : Key) :
    Generated.lastGenerated (step now store (.xtrimMaxLen key maxlen)).2 k =
      Generated.lastGenerated store k :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_lastGenerated now store key maxlen k

/-- After XTRIM, a generated XADD derives the same candidate ID it would have derived
without the trim. -/
theorem step_xtrim_candidate (now later : UInt64) (store : Store) (key : Key)
    (maxlen : Nat) (k : Key) (spec : Generated.IDSpec) :
    Generated.candidate later
        (Generated.lastGenerated (step now store (.xtrimMaxLen key maxlen)).2 k) spec =
      Generated.candidate later (Generated.lastGenerated store k) spec := by
  rw [step_xtrim_lastGenerated]

/-- XTRIM keeps every stream in the store valid. -/
theorem step_xtrim_valid (now : UInt64) {store : Store} (key : Key) (maxlen : Nat)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (step now store (.xtrimMaxLen key maxlen)).2 :=
  Proofs.Servers.Redis.Data.Stream.Trim.step_xtrim_valid now key maxlen valid

/-- Errors leave the store unchanged. -/
theorem error_preserves_store {now : UInt64} {store next : Store} {command : Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Stream.Trim.error_preserves_store h

end Trim

end Silmaril.Servers.Redis.Data.Stream
