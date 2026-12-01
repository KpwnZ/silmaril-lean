module

public import Silmaril.Servers.Redis.Data.Stream.AddMinID.Defs
import Silmaril.Servers.Redis.Data.Stream.Thms
import Silmaril.Servers.Redis.Data.Stream.Generated.Thms
import Silmaril.Servers.Redis.Data.Stream.TrimMinID.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.AddMinID

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.AddMinID

private abbrev DataValue := Silmaril.Servers.Redis.Data.Value

/-! ## IDs -/

private theorem maxComponent_toNat : ID.maxComponent.toNat = 2 ^ 64 - 1 := rfl

theorem below_iff (id cutoff : ID) : id.below cutoff = true ↔ compare id cutoff = .lt := by
  simp [ID.below]

theorem ne_min_of_advance {last id : ID} (h : compare last id = .lt) : id ≠ ID.min := by
  intro he
  have := Generated.nonzero_of_advance h
  rw [he] at this
  simp [Std.ReflOrd.compare_self] at this

theorem ne_max_of_advance {last id : ID} (h : compare last id = .lt) : last ≠ ID.max := by
  intro he
  rw [he, Generated.compare_lt_iff] at h
  simp only [ID.max, UInt64.lt_iff_toNat_lt, maxComponent_toNat] at h
  have := UInt64.toNat_lt id.ms
  have := UInt64.toNat_lt id.seq
  omega

theorem min_lt_of_ne {id : ID} (nonzero : id ≠ ID.min) : compare ID.min id = .lt := by
  rw [Generated.compare_lt_iff]
  have hne : ¬ (id.ms = 0 ∧ id.seq = 0) := fun ⟨hm, hs⟩ => nonzero (by cases id; simp_all [ID.min])
  simp only [ID.min, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, ← UInt64.toNat_inj] at hne ⊢
  omega

/-! ## Values -/

theorem appendTrim_lastGenerated (value : Stream.Value) (entry : Entry) (cutoff : ID) :
    ((value.append entry).trimMinID cutoff).lastGenerated = entry.id := rfl

/-- A new entry not below the cutoff stays newest, after the old entries MINID keeps. -/
theorem appendTrim_keep (value : Stream.Value) (entry : Entry) {cutoff : ID}
    (keep : compare entry.id cutoff ≠ .lt) :
    (value.append entry).trimMinID cutoff =
      ⟨(value.trimMinID cutoff).entries ++ [entry], entry.id⟩ := by
  have hn : entry.id.below cutoff = false := by
    cases hb : entry.id.below cutoff
    · rfl
    · exact absurd ((below_iff _ _).mp hb) keep
  simp only [Stream.Value.trimMinID, Stream.Value.append, List.dropWhile_append]
  split
  · rename_i he
    simp only [List.isEmpty_iff] at he
    simp [he, hn]
  · rfl

/-- On a valid stream, a cutoff above the new ID empties the stream and keeps the new ID. -/
theorem appendTrim_above {value : Stream.Value} {entry : Entry} (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) {cutoff : ID}
    (above : compare entry.id cutoff = .lt) :
    (value.append entry).trimMinID cutoff = ⟨[], entry.id⟩ :=
  Stream.Value.trimMinID_of_lastGenerated_lt
    (Stream.Value.valid_append valid (Generated.nonzero_of_advance advance) advance) above

/-- On a valid stream, a cutoff equal to the new ID keeps exactly the new entry. -/
theorem appendTrim_self {value : Stream.Value} {entry : Entry} (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) :
    (value.append entry).trimMinID entry.id = ⟨[entry], entry.id⟩ := by
  rw [appendTrim_keep value entry (by simp [Std.ReflOrd.compare_self]),
    Stream.Value.trimMinID_of_lastGenerated_lt valid advance]
  rfl

/-- On a valid stream the result is decided by the new ID alone: below the cutoff, nothing
is left; otherwise the kept old entries are followed by the new one. -/
theorem appendTrim {value : Stream.Value} {entry : Entry} (valid : value.Valid)
    (advance : compare value.lastGenerated entry.id = .lt) (cutoff : ID) :
    (value.append entry).trimMinID cutoff =
      if compare entry.id cutoff = .lt then ⟨[], entry.id⟩
      else ⟨(value.trimMinID cutoff).entries ++ [entry], entry.id⟩ := by
  split
  · exact appendTrim_above valid advance ‹_›
  · exact appendTrim_keep value entry ‹_›

/-! ## Handler -/

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

theorem step_zero (now : UInt64) (store : Store) (key : Key) (cutoff : ID) {entry : Entry}
    (zero : entry.id = ID.min) :
    AddMinID.step now store (.xaddMinID key cutoff entry) = (.error .streamZeroID, store) := by
  simp only [AddMinID.step, AddMinID.execute, zero]
  rfl

theorem step_wrongType (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {entry : Entry} {value : Silmaril.Servers.Redis.Data.Value} (nonzero : entry.id ≠ ID.min)
    (stored : store key = some value) (other : ∀ stream, value ≠ .stream stream) :
    AddMinID.step now store (.xaddMinID key cutoff entry) = (.error .wrongType, store) := by
  cases value with
  | stream s => exact absurd rfl (other s)
  | _ => simp [AddMinID.step, AddMinID.execute, nonzero, getStream, stored]; rfl

theorem step_exhausted (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {entry : Entry} {value : Stream.Value} (nonzero : entry.id ≠ ID.min)
    (stored : store key = some (.stream value)) (full : value.lastGenerated = ID.max) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      (.error .streamIDExhausted, store) := by
  simp [AddMinID.step, AddMinID.execute, nonzero, getStream, stored, full, ok_bind]
  rfl

theorem step_notIncreasing (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {entry : Entry} {value : Stream.Value} (nonzero : entry.id ≠ ID.min)
    (stored : store key = some (.stream value)) (open_ : value.lastGenerated ≠ ID.max)
    (stale : compare value.lastGenerated entry.id ≠ .lt) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      (.error .streamIDNotIncreasing, store) := by
  have hs : (compare value.lastGenerated entry.id).isGE = true := by
    cases hc : compare value.lastGenerated entry.id <;> simp_all [Ordering.isGE]
  simp [AddMinID.step, AddMinID.execute, nonzero, getStream, stored, open_, hs, ok_bind]
  rfl

theorem step_ok (now : UInt64) {store : Store} {key : Key} (cutoff : ID) {entry : Entry}
    {old : Option Stream.Value} (found : getStream store key = .ok old)
    (advance : compare (old.getD .empty).lastGenerated entry.id = .lt) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream (((old.getD .empty).append entry).trimMinID cutoff)))) := by
  have nonzero := ne_min_of_advance advance
  have open_ := ne_max_of_advance advance
  have hs : (compare (old.getD .empty).lastGenerated entry.id).isLT = true := by
    rw [advance]; rfl
  simp only [AddMinID.step, AddMinID.execute, found, ok_bind]
  simp [nonzero, open_, hs]
  rfl

theorem step_missing (now : UInt64) {store : Store} {key : Key} (cutoff : ID) {entry : Entry}
    (nonzero : entry.id ≠ ID.min) (missing : store key = none) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((Stream.Value.empty.append entry).trimMinID cutoff)))) :=
  step_ok now cutoff (old := none) (by simp [getStream, missing]) (min_lt_of_ne nonzero)

theorem step_append (now : UInt64) {store : Store} {key : Key} (cutoff : ID) {entry : Entry}
    {value : Stream.Value} (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((value.append entry).trimMinID cutoff)))) :=
  step_ok now cutoff (old := some value) (by simp [getStream, stored]) advance

theorem error_preserves_store {now : UInt64} {store next : Store} {command : AddMinID.Command}
    {reason : Error} (h : AddMinID.step now store command = (.error reason, next)) :
    next = store := by
  unfold AddMinID.step at h
  split at h
  · cases h
  · exact (Prod.mk.inj h).2.symm

/-- Every outcome is one of the cases above. -/
theorem step_cases (now : UInt64) (store : Store) (key : Key) (cutoff : ID) (entry : Entry) :
    (entry.id = ID.min ∧
      AddMinID.step now store (.xaddMinID key cutoff entry) = (.error .streamZeroID, store)) ∨
    (entry.id ≠ ID.min ∧ getStream store key = .error .wrongType ∧
      AddMinID.step now store (.xaddMinID key cutoff entry) = (.error .wrongType, store)) ∨
    (∃ value, entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated = ID.max ∧
      AddMinID.step now store (.xaddMinID key cutoff entry) =
        (.error .streamIDExhausted, store)) ∨
    (∃ value, entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated ≠ ID.max ∧ compare value.lastGenerated entry.id ≠ .lt ∧
      AddMinID.step now store (.xaddMinID key cutoff entry) =
        (.error .streamIDNotIncreasing, store)) ∨
    (∃ old, getStream store key = .ok old ∧
      compare (old.getD .empty).lastGenerated entry.id = .lt ∧
      AddMinID.step now store (.xaddMinID key cutoff entry) =
        (.ok entry.id.reply,
          store.write key
            (some (.stream (((old.getD .empty).append entry).trimMinID cutoff))))) := by
  by_cases hz : entry.id = ID.min
  · exact .inl ⟨hz, step_zero now store key cutoff hz⟩
  · cases hs : store key with
    | none =>
      have found : getStream store key = .ok none := by simp [getStream, hs]
      exact .inr (.inr (.inr (.inr ⟨none, found, min_lt_of_ne hz,
        step_missing now cutoff hz hs⟩)))
    | some value =>
      cases value with
      | stream value =>
        by_cases hf : value.lastGenerated = ID.max
        · exact .inr (.inr (.inl ⟨value, hz, rfl, hf, step_exhausted now cutoff hz hs hf⟩))
        · by_cases ha : compare value.lastGenerated entry.id = .lt
          · exact .inr (.inr (.inr (.inr ⟨some value, by simp [getStream, hs], ha,
              step_append now cutoff hs ha⟩)))
          · exact .inr (.inr (.inr (.inl ⟨value, hz, rfl, hf, ha,
              step_notIncreasing now cutoff hz hs hf ha⟩)))
      | _ =>
        exact .inr (.inl ⟨hz, by simp [getStream, hs],
          step_wrongType now cutoff hz hs (fun _ h => by cases h)⟩)

/-! ## Compatibility with the landed commands -/

private theorem write_write (store : Store) (key : Key) (a b : Option DataValue) :
    (store.write key a).write key b = store.write key b := by
  funext k; simp only [Store.write]; split <;> rfl

private theorem write_same (store : Store) (key : Key) (a : Option DataValue) :
    store.write key a key = a := by
  simp [Store.write]

theorem stored_of_getStream {store : Store} {key : Key} {value : Stream.Value}
    (h : getStream store key = .ok (some value)) : store key = some (.stream value) := by
  unfold getStream at h
  split at h
  · cases h
  · rename_i hv; cases h; exact hv
  · cases h

theorem xadd_ok {store : Store} {key : Key} {entry : Entry} {old : Option Stream.Value}
    (found : getStream store key = .ok old)
    (advance : compare (old.getD .empty).lastGenerated entry.id = .lt) :
    Stream.step store (.xadd key entry) =
      (.ok entry.id.reply, store.write key (some (.stream ((old.getD .empty).append entry)))) := by
  have nonzero := ne_min_of_advance advance
  have open_ := ne_max_of_advance advance
  have hs : (compare (old.getD .empty).lastGenerated entry.id).isLT = true := by
    rw [advance]; rfl
  simp only [Stream.step, Stream.execute, found, ok_bind]
  simp [nonzero, open_, hs]
  rfl

/-- The transition has the reply and error of the landed explicit XADD, and the store that
landed XTRIM MINID would leave after it. -/
theorem step_eq_xadd_xtrim (now : UInt64) (store : Store) (key : Key) (cutoff : ID)
    (entry : Entry) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      match Stream.step store (.xadd key entry) with
      | (.ok reply, mid) => (.ok reply, (TrimMinID.step now mid (.xtrimMinID key cutoff)).2)
      | (.error reason, _) => (.error reason, store) := by
  rcases step_cases now store key cutoff entry with
    ⟨hz, e⟩ | ⟨hz, hg, e⟩ | ⟨v, hz, hs, hf, e⟩ | ⟨v, hz, hs, hf, ha, e⟩ |
      ⟨old, found, advance, e⟩ <;> rw [e]
  · simp [Stream.step, Stream.execute, hz]; rfl
  · simp [Stream.step, Stream.execute, hz, hg]; rfl
  · simp [Stream.step, Stream.execute, hz, getStream, hs, hf, ok_bind]; rfl
  · have hge : (compare v.lastGenerated entry.id).isGE = true := by
      cases hc : compare v.lastGenerated entry.id <;> simp_all [Ordering.isGE]
    simp [Stream.step, Stream.execute, hz, getStream, hs, hf, hge, ok_bind]; rfl
  · rw [xadd_ok found advance]
    simp only
    have mid := write_same store key (some (.stream ((old.getD .empty).append entry)))
    by_cases hr : ((old.getD .empty).append entry).minIDRemoved cutoff = 0
    · rw [TrimMinID.step_xtrim_noop now mid hr]
      have hl : ((old.getD .empty).append entry).trimMinID cutoff =
          (old.getD .empty).append entry := by
        rw [Stream.Value.trimMinID_eq_trimMaxLen, hr, Nat.sub_zero,
          Stream.Value.trimMaxLen_of_le (Nat.le_refl _)]
      rw [hl]
    · rw [TrimMinID.step_xtrim now mid (Nat.pos_of_ne_zero hr), write_write]

/-- A typed cutoff of `0-0` removes nothing: the transition is the landed explicit XADD. -/
theorem step_min (now : UInt64) (store : Store) (key : Key) (entry : Entry) :
    AddMinID.step now store (.xaddMinID key ID.min entry) = Stream.step store (.xadd key entry) := by
  rcases step_cases now store key ID.min entry with
    ⟨hz, e⟩ | ⟨hz, hg, e⟩ | ⟨v, hz, hs, hf, e⟩ | ⟨v, hz, hs, hf, ha, e⟩ |
      ⟨old, found, advance, e⟩ <;> rw [e]
  · simp [Stream.step, Stream.execute, hz]; rfl
  · simp [Stream.step, Stream.execute, hz, hg]; rfl
  · simp [Stream.step, Stream.execute, hz, getStream, hs, hf, ok_bind]; rfl
  · have hge : (compare v.lastGenerated entry.id).isGE = true := by
      cases hc : compare v.lastGenerated entry.id <;> simp_all [Ordering.isGE]
    simp [Stream.step, Stream.execute, hz, getStream, hs, hf, hge, ok_bind]; rfl
  · rw [xadd_ok found advance, Stream.Value.trimMinID_min]

private theorem inRange {maxlen : Nat} (h : maxlen < 2 ^ 63) :
    checkInteger (maxlen : Int) = .ok () := by
  unfold checkInteger
  split
  · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; omega
  · rfl

/-- On a key that holds a stream or nothing, MINID is the landed XADD MAXLEN whose count is
the number of entries MINID keeps after the append, replies, errors and store alike. -/
theorem step_eq_addMaxLen (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    (entry : Entry) {old : Option Stream.Value} (found : getStream store key = .ok old)
    (bounded : (old.getD .empty).entries.length + 1 < 2 ^ 63) :
    AddMinID.step now store (.xaddMinID key cutoff entry) =
      AddMaxLen.step now store (.xaddMaxLen key
        (((old.getD .empty).append entry).entries.length -
          ((old.getD .empty).append entry).minIDRemoved cutoff) entry) := by
  have h : ((old.getD .empty).append entry).entries.length -
      ((old.getD .empty).append entry).minIDRemoved cutoff < 2 ^ 63 := by
    simp only [Stream.Value.append, List.length_append, List.length_singleton]; omega
  simp only [AddMinID.step, AddMinID.execute, AddMaxLen.step, AddMaxLen.execute, inRange h,
    ok_bind, found, Stream.Value.trimMinID_eq_trimMaxLen]
  rfl

/-! ## Invariants and later observations -/

private theorem write_valid {store : Store} {key : Key} {value : Stream.Value}
    (valid : Generated.StreamsValid store) (hv : value.Valid) :
    Generated.StreamsValid (store.write key (some (.stream value))) := by
  intro k v hk
  simp only [Store.write] at hk
  split at hk
  · cases hk; exact hv
  · exact valid k v hk

private theorem base_valid {store : Store} {key : Key} {old : Option Stream.Value}
    (valid : Generated.StreamsValid store) (found : getStream store key = .ok old) :
    (old.getD .empty).Valid := by
  cases old with
  | none => exact Stream.Value.valid_empty
  | some v => exact valid key v (stored_of_getStream found)

theorem step_valid (now : UInt64) {store : Store} (key : Key) (cutoff : ID) (entry : Entry)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (AddMinID.step now store (.xaddMinID key cutoff entry)).2 := by
  rcases step_cases now store key cutoff entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ |
      ⟨old, found, advance, e⟩ <;> rw [e]
  all_goals try exact valid
  exact write_valid valid (Stream.Value.valid_trimMinID
    (Stream.Value.valid_append (base_valid valid found)
      (Generated.nonzero_of_advance advance) advance) cutoff)

theorem step_other (now : UInt64) (store : Store) {key k : Key} (cutoff : ID) (entry : Entry)
    (hk : k ≠ key) :
    (AddMinID.step now store (.xaddMinID key cutoff entry)).2 k = store k := by
  rcases step_cases now store key cutoff entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ |
      ⟨old, -, -, e⟩ <;> rw [e]
  simp [Store.write, hk]

theorem step_ok_key (now : UInt64) {store : Store} {key : Key} {cutoff : ID} {entry : Entry}
    {reply : Reply}
    (hok : (AddMinID.step now store (.xaddMinID key cutoff entry)).1 = .ok reply) :
    reply = entry.id.reply ∧ ∃ value,
      (AddMinID.step now store (.xaddMinID key cutoff entry)).2 key = some (.stream value) ∧
      value.lastGenerated = entry.id ∧
      (compare entry.id cutoff ≠ .lt → value.entries.getLast? = some entry) := by
  rcases step_cases now store key cutoff entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ |
      ⟨old, -, -, e⟩ <;> rw [e] at hok ⊢ <;> cases hok
  refine ⟨rfl, _, write_same _ _ _, rfl, fun keep => ?_⟩
  rw [appendTrim_keep _ _ keep]
  simp

/-- On valid streams, a successful step leaves exactly the decided value at `key`. -/
theorem step_ok_valid (now : UInt64) {store : Store} {key : Key} {cutoff : ID} {entry : Entry}
    {reply : Reply} (valid : Generated.StreamsValid store)
    (hok : (AddMinID.step now store (.xaddMinID key cutoff entry)).1 = .ok reply) :
    ∃ old, getStream store key = .ok old ∧
      (AddMinID.step now store (.xaddMinID key cutoff entry)).2 key =
        some (.stream (if compare entry.id cutoff = .lt then ⟨[], entry.id⟩
          else ⟨((old.getD .empty).trimMinID cutoff).entries ++ [entry], entry.id⟩)) := by
  rcases step_cases now store key cutoff entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ |
      ⟨old, found, advance, e⟩ <;> rw [e] at hok ⊢ <;> cases hok
  exact ⟨old, found, by
    show store.write key _ key = _
    rw [write_same, appendTrim (base_valid valid found) advance]⟩

end Silmaril.Proofs.Servers.Redis.Data.Stream.AddMinID
