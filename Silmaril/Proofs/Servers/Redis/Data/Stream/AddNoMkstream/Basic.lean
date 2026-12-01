module

public import Silmaril.Servers.Redis.Data.Stream.AddNoMkstream.Defs
public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs
import Silmaril.Servers.Redis.Data.Stream.AddMinID.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.AddNoMkstream

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.AddNoMkstream

/-! ## Checks before the lookup -/

private theorem checkInteger_nat (count : Nat) :
    checkInteger (count : Int) =
      if count < 2 ^ 63 then .ok () else .error .invalidInteger := by
  unfold checkInteger
  by_cases h : count < 2 ^ 63
  · have : ((count : Int) < -(2 ^ 63) || 2 ^ 63 ≤ (count : Int)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt]; omega
    simp only [this, h, Bool.false_eq_true, ↓reduceIte]
  · have : ((count : Int) < -(2 ^ 63) || 2 ^ 63 ≤ (count : Int)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [this, h, ↓reduceIte]

/-- The checks before the lookup, as one expression. -/
theorem precheck_eq (entry : Entry) (trim : Trim) :
    trim.precheck entry =
      match trim with
      | .maxLen count =>
        if count < 2 ^ 63 then
          if entry.id = ID.min then .error .streamZeroID else .ok ()
        else .error .invalidInteger
      | .minID _ => if entry.id = ID.min then .error .streamZeroID else .ok () := by
  cases trim with
  | maxLen count =>
    simp only [Trim.precheck, checkInteger_nat]
    by_cases h : count < 2 ^ 63 <;> by_cases z : entry.id = ID.min <;> simp [h, z] <;> rfl
  | minID cutoff =>
    simp only [Trim.precheck]
    by_cases z : entry.id = ID.min <;> simp [z] <;> rfl

theorem precheck_eq_ok (entry : Entry) (trim : Trim) :
    trim.precheck entry = .ok () ↔
      entry.id ≠ ID.min ∧ ∀ count, trim = .maxLen count → count < 2 ^ 63 := by
  rw [precheck_eq]
  cases trim with
  | maxLen count =>
    by_cases h : count < 2 ^ 63 <;> by_cases z : entry.id = ID.min <;> simp [h, z]
  | minID cutoff =>
    by_cases z : entry.id = ID.min <;> simp [z]

/-- The landed trimmed XADD fails with every error of the checks before the lookup. -/
theorem xadd_of_precheck (now : UInt64) (store : Store) (key : Key) {entry : Entry}
    {trim : Trim} {reason : Error} (h : trim.precheck entry = .error reason) :
    AddMinID.execute now store (trim.xadd key entry) = .error reason := by
  rw [precheck_eq] at h
  cases trim with
  | maxLen count =>
    simp only [Trim.xadd, AddMinID.execute, AddMaxLen.execute, checkInteger_nat]
    by_cases hr : count < 2 ^ 63
    · by_cases z : entry.id = ID.min
      · simp [hr, z] at h ⊢; cases h; rfl
      · simp [hr, z] at h
    · simp [hr] at h ⊢; cases h; rfl
  | minID cutoff =>
    simp only [Trim.xadd, AddMinID.execute]
    by_cases z : entry.id = ID.min
    · simp [z] at h ⊢; cases h; rfl
    · simp [z] at h

/-! ## The handler -/

theorem execute_eq (now : UInt64) (store : Store) (key : Key) (trim : Trim) (entry : Entry) :
    execute now store (.xaddNoMkstream key trim entry) =
      match trim.precheck entry with
      | .error reason => .error reason
      | .ok () => if (store key).isNone then .ok (.null, store)
          else AddMinID.execute now store (trim.xadd key entry) := by
  simp only [AddNoMkstream.execute]
  cases trim.precheck entry <;> rfl

theorem step_eq (now : UInt64) (store : Store) (key : Key) (trim : Trim) (entry : Entry) :
    step now store (.xaddNoMkstream key trim entry) =
      if (store key).isNone then
        match trim.precheck entry with
        | .error reason => (.error reason, store)
        | .ok () => (.ok .null, store)
      else AddMinID.step now store (trim.xadd key entry) := by
  simp only [AddNoMkstream.step, AddMinID.step, execute_eq]
  cases hp : trim.precheck entry with
  | error reason =>
    simp only
    split
    · rfl
    · rw [xadd_of_precheck now store key hp]
  | ok u =>
    simp only
    by_cases hk : (store key).isNone = true
    · simp [hk]
    · simp [hk]; rfl

theorem step_prelookup (now : UInt64) (store : Store) (key : Key) {trim : Trim}
    {entry : Entry} {reason : Error} (h : trim.precheck entry = .error reason) :
    step now store (.xaddNoMkstream key trim entry) = (.error reason, store) := by
  rw [step_eq]
  split
  · rw [h]
  · simp only [AddMinID.step, xadd_of_precheck now store key h]

theorem step_missing (now : UInt64) {store : Store} {key : Key} {trim : Trim} {entry : Entry}
    (ok : trim.precheck entry = .ok ()) (missing : store key = none) :
    step now store (.xaddNoMkstream key trim entry) = (.ok .null, store) := by
  rw [step_eq]
  simp [missing, ok]

theorem step_present (now : UInt64) {store : Store} {key : Key} (trim : Trim) (entry : Entry)
    (present : (store key).isSome) :
    step now store (.xaddNoMkstream key trim entry) =
      AddMinID.step now store (trim.xadd key entry) := by
  rw [step_eq]
  cases h : store key with
  | none => simp [h] at present
  | some _ => rfl

theorem step_missing_store (now : UInt64) {store : Store} {key : Key} (trim : Trim)
    (entry : Entry) (missing : store key = none) :
    (step now store (.xaddNoMkstream key trim entry)).2 = store := by
  rw [step_eq]
  simp only [missing, Option.isNone_none, ↓reduceIte]
  cases trim.precheck entry <;> rfl

theorem step_wrongType (now : UInt64) {store : Store} {key : Key} {trim : Trim}
    {entry : Entry} {value : Silmaril.Servers.Redis.Data.Value}
    (ok : trim.precheck entry = .ok ()) (stored : store key = some value)
    (other : ∀ stream, value ≠ .stream stream) :
    AddNoMkstream.step now store (.xaddNoMkstream key trim entry) = (.error .wrongType, store) := by
  rw [step_present now trim entry (by simp [stored])]
  obtain ⟨nonzero, range⟩ := (precheck_eq_ok entry trim).mp ok
  cases trim with
  | maxLen count => exact AddMaxLen.step_wrongType now (range count rfl) nonzero stored other
  | minID cutoff => exact AddMinID.step_wrongType now cutoff nonzero stored other

theorem error_preserves_store {now : UInt64} {store next : Store} {command : AddNoMkstream.Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store := by
  simp only [AddNoMkstream.step] at h
  split at h
  · cases h
  · cases h; rfl

/-- The landed trimmed XADD replies with the appended ID on success. -/
theorem xadd_ok_reply (now : UInt64) {store : Store} {key : Key} {trim : Trim} {entry : Entry}
    {reply : Reply} (hok : (AddMinID.step now store (trim.xadd key entry)).1 = .ok reply) :
    reply = entry.id.reply ∧ ∃ value,
      (AddMinID.step now store (trim.xadd key entry)).2 key = some (.stream value) ∧
      value.lastGenerated = entry.id := by
  cases trim with
  | maxLen count =>
    obtain ⟨hr, value, stored, last, -⟩ := AddMaxLen.step_ok_key now hok
    exact ⟨hr, value, stored, last⟩
  | minID cutoff =>
    obtain ⟨hr, value, stored, last, -⟩ := AddMinID.step_ok_key now hok
    exact ⟨hr, value, stored, last⟩

theorem step_null_iff (now : UInt64) (store : Store) (key : Key) (trim : Trim)
    (entry : Entry) :
    (step now store (.xaddNoMkstream key trim entry)).1 = .ok .null ↔
      trim.precheck entry = .ok () ∧ store key = none := by
  constructor
  · intro h
    cases hk : store key with
    | some v =>
      rw [step_present now trim entry (by simp [hk])] at h
      obtain ⟨hr, -⟩ := xadd_ok_reply now h
      cases hr
    | none =>
      refine ⟨?_, rfl⟩
      rw [step_eq] at h
      simp only [hk, Option.isNone_none, ↓reduceIte] at h
      cases hp : trim.precheck entry with
      | error reason => rw [hp] at h; cases h
      | ok u => rfl
  · rintro ⟨ok, missing⟩
    rw [step_missing now ok missing]

theorem step_other (now : UInt64) (store : Store) {key k : Key} (trim : Trim) (entry : Entry)
    (hk : k ≠ key) : (step now store (.xaddNoMkstream key trim entry)).2 k = store k := by
  cases h : store key with
  | none => rw [step_missing_store now trim entry h]
  | some _ =>
    rw [step_present now trim entry (by simp [h])]
    cases trim with
    | maxLen count => exact AddMaxLen.step_other now store count entry hk
    | minID cutoff => exact AddMinID.step_other now store cutoff entry hk

theorem step_valid (now : UInt64) {store : Store} (key : Key) (trim : Trim) (entry : Entry)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (step now store (.xaddNoMkstream key trim entry)).2 := by
  cases h : store key with
  | none => rw [step_missing_store now trim entry h]; exact valid
  | some _ =>
    rw [step_present now trim entry (by simp [h])]
    cases trim with
    | maxLen count => exact AddMaxLen.step_valid now key count entry valid
    | minID cutoff => exact AddMinID.step_valid now key cutoff entry valid

/-! ## Legacy NOMKSTREAM -/

/-- `MINID 0-0` trims nothing: the step is the landed NOMKSTREAM explicit XADD. -/
theorem step_min (now : UInt64) (store : Store) (key : Key) (entry : Entry) :
    step now store (.xaddNoMkstream key (.minID ID.min) entry) =
      Stream.step store (.xadd key entry true) := by
  by_cases z : entry.id = ID.min
  · rw [step_prelookup now store key (by simp [Trim.precheck, z]; rfl)]
    simp [Stream.step, Stream.execute, z]
    rfl
  · cases h : store key with
    | none =>
      rw [step_missing now (by simp [Trim.precheck, z]; rfl) h]
      simp [Stream.step, Stream.execute, z, getStream, h]
      rfl
    | some v =>
      rw [step_present now _ entry (by simp [h])]
      simp only [Trim.xadd]
      rw [AddMinID.step_min]
      cases v <;> simp [Stream.step, Stream.execute, z, getStream, h] <;> rfl

end Silmaril.Proofs.Servers.Redis.Data.Stream.AddNoMkstream
