module

public import Silmaril.Servers.Redis.Data.Stream.AddMaxLen.Defs
import Silmaril.Servers.Redis.Data.Stream.Thms
import Silmaril.Servers.Redis.Data.Stream.Generated.Thms
import Silmaril.Servers.Redis.Data.Stream.Trim.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.AddMaxLen

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.AddMaxLen

private abbrev DataValue := Silmaril.Servers.Redis.Data.Value

/-! ## Values -/

theorem appendTrim_lastGenerated (value : Stream.Value) (entry : Entry) (maxlen : Nat) :
    ((value.append entry).trimMaxLen maxlen).lastGenerated = entry.id := rfl

theorem appendTrim_entries (value : Stream.Value) (entry : Entry) (maxlen : Nat) :
    ((value.append entry).trimMaxLen maxlen).entries =
      (value.entries ++ [entry]).drop (value.entries.length + 1 - maxlen) := by
  simp [Stream.Value.trimMaxLen, Stream.Value.append]

theorem appendTrim_length (value : Stream.Value) (entry : Entry) (maxlen : Nat) :
    ((value.append entry).trimMaxLen maxlen).entries.length =
      min (value.entries.length + 1) maxlen := by
  rw [Stream.Value.trimMaxLen_length]
  simp [Stream.Value.append]

theorem appendTrim_zero (value : Stream.Value) (entry : Entry) :
    (value.append entry).trimMaxLen 0 = ⟨[], entry.id⟩ := by
  rw [Stream.Value.trimMaxLen_zero]; rfl

theorem appendTrim_getLast (value : Stream.Value) (entry : Entry) {maxlen : Nat}
    (h : 0 < maxlen) :
    ((value.append entry).trimMaxLen maxlen).entries.getLast? = some entry := by
  rw [appendTrim_entries, List.getLast?_drop]
  split
  · rename_i hl; simp at hl; omega
  · simp

/-! ## IDs -/

private theorem maxComponent_toNat : ID.maxComponent.toNat = 2 ^ 64 - 1 := rfl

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

/-! ## Handler -/

private theorem inRange {maxlen : Nat} (h : maxlen < 2 ^ 63) :
    checkInteger (maxlen : Int) = .ok () := by
  unfold checkInteger
  split
  · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; omega
  · rfl

private theorem outOfRange {maxlen : Nat} (h : 2 ^ 63 ≤ maxlen) :
    checkInteger (maxlen : Int) = .error .invalidInteger := by
  unfold checkInteger
  split
  · rfl
  · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc; omega

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem step_range (now : UInt64) (store : Store) (key : Key) {maxlen : Nat} (entry : Entry)
    (h : 2 ^ 63 ≤ maxlen) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.error .invalidInteger, store) := by
  simp only [AddMaxLen.step, AddMaxLen.execute, outOfRange h, error_bind]

theorem step_zero (now : UInt64) (store : Store) (key : Key) {maxlen : Nat} {entry : Entry}
    (h : maxlen < 2 ^ 63) (zero : entry.id = ID.min) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.error .streamZeroID, store) := by
  simp only [AddMaxLen.step, AddMaxLen.execute, inRange h, ok_bind, zero]
  rfl

theorem step_wrongType (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {value : Silmaril.Servers.Redis.Data.Value} (h : maxlen < 2 ^ 63)
    (nonzero : entry.id ≠ ID.min) (stored : store key = some value)
    (other : ∀ stream, value ≠ .stream stream) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) = (.error .wrongType, store) := by
  cases value with
  | stream s => exact absurd rfl (other s)
  | _ => simp [AddMaxLen.step, AddMaxLen.execute, inRange h, nonzero, getStream, stored,
      ok_bind, error_bind]

theorem step_exhausted (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {value : Stream.Value} (h : maxlen < 2 ^ 63)
    (nonzero : entry.id ≠ ID.min) (stored : store key = some (.stream value))
    (full : value.lastGenerated = ID.max) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.error .streamIDExhausted, store) := by
  simp [AddMaxLen.step, AddMaxLen.execute, inRange h, nonzero, getStream, stored, full,
    ok_bind]
  rfl

theorem step_notIncreasing (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {entry : Entry} {value : Stream.Value} (h : maxlen < 2 ^ 63)
    (nonzero : entry.id ≠ ID.min) (stored : store key = some (.stream value))
    (open_ : value.lastGenerated ≠ ID.max)
    (stale : compare value.lastGenerated entry.id ≠ .lt) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.error .streamIDNotIncreasing, store) := by
  have hs : (compare value.lastGenerated entry.id).isGE = true := by
    cases hc : compare value.lastGenerated entry.id <;> simp_all [Ordering.isGE]
  simp [AddMaxLen.step, AddMaxLen.execute, inRange h, nonzero, getStream, stored, open_, hs,
    ok_bind]
  rfl

theorem step_ok (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    {old : Option Stream.Value} (h : maxlen < 2 ^ 63) (found : getStream store key = .ok old)
    (advance : compare (old.getD .empty).lastGenerated entry.id = .lt) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream (((old.getD .empty).append entry).trimMaxLen maxlen)))) := by
  have nonzero := ne_min_of_advance advance
  have open_ := ne_max_of_advance advance
  have hs : (compare (old.getD .empty).lastGenerated entry.id).isLT = true := by
    rw [advance]; rfl
  simp only [AddMaxLen.step, AddMaxLen.execute, inRange h, ok_bind, found]
  simp [nonzero, open_, hs]
  rfl

theorem step_missing (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    (h : maxlen < 2 ^ 63) (nonzero : entry.id ≠ ID.min) (missing : store key = none) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((Stream.Value.empty.append entry).trimMaxLen maxlen)))) :=
  step_ok now h (old := none) (by simp [getStream, missing]) (min_lt_of_ne nonzero)

theorem step_append (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    {value : Stream.Value} (h : maxlen < 2 ^ 63) (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      (.ok entry.id.reply,
        store.write key (some (.stream ((value.append entry).trimMaxLen maxlen)))) :=
  step_ok now h (old := some value) (by simp [getStream, stored]) advance

theorem error_preserves_store {now : UInt64} {store next : Store} {command : AddMaxLen.Command}
    {reason : Error} (h : AddMaxLen.step now store command = (.error reason, next)) :
    next = store := by
  unfold AddMaxLen.step at h
  split at h
  · cases h
  · exact (Prod.mk.inj h).2.symm

/-- Every outcome is one of the cases above. -/
theorem step_cases (now : UInt64) (store : Store) (key : Key) (maxlen : Nat) (entry : Entry) :
    (2 ^ 63 ≤ maxlen ∧
      AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
        (.error .invalidInteger, store)) ∨
    (maxlen < 2 ^ 63 ∧ entry.id = ID.min ∧
      AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
        (.error .streamZeroID, store)) ∨
    (maxlen < 2 ^ 63 ∧ entry.id ≠ ID.min ∧ getStream store key = .error .wrongType ∧
      AddMaxLen.step now store (.xaddMaxLen key maxlen entry) = (.error .wrongType, store)) ∨
    (∃ value, maxlen < 2 ^ 63 ∧ entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated = ID.max ∧
      AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
        (.error .streamIDExhausted, store)) ∨
    (∃ value, maxlen < 2 ^ 63 ∧ entry.id ≠ ID.min ∧ store key = some (.stream value) ∧
      value.lastGenerated ≠ ID.max ∧ compare value.lastGenerated entry.id ≠ .lt ∧
      AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
        (.error .streamIDNotIncreasing, store)) ∨
    (∃ old, maxlen < 2 ^ 63 ∧ getStream store key = .ok old ∧
      compare (old.getD .empty).lastGenerated entry.id = .lt ∧
      AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
        (.ok entry.id.reply,
          store.write key
            (some (.stream (((old.getD .empty).append entry).trimMaxLen maxlen))))) := by
  by_cases hr : maxlen < 2 ^ 63
  · by_cases hz : entry.id = ID.min
    · exact .inr (.inl ⟨hr, hz, step_zero now store key hr hz⟩)
    · cases hs : store key with
      | none =>
        have found : getStream store key = .ok none := by simp [getStream, hs]
        exact .inr (.inr (.inr (.inr (.inr ⟨none, hr, found, min_lt_of_ne hz,
          step_missing now hr hz hs⟩))))
      | some value =>
        cases value with
        | stream value =>
          by_cases hf : value.lastGenerated = ID.max
          · exact .inr (.inr (.inr (.inl ⟨value, hr, hz, rfl, hf,
              step_exhausted now hr hz hs hf⟩)))
          · by_cases ha : compare value.lastGenerated entry.id = .lt
            · exact .inr (.inr (.inr (.inr (.inr ⟨some value, hr, by simp [getStream, hs], ha,
                step_append now hr hs ha⟩))))
            · exact .inr (.inr (.inr (.inr (.inl ⟨value, hr, hz, rfl, hf, ha,
                step_notIncreasing now hr hz hs hf ha⟩))))
        | _ =>
          exact .inr (.inr (.inl ⟨hr, hz, by simp [getStream, hs],
            step_wrongType now hr hz hs (fun _ h => by cases h)⟩))
  · exact .inl ⟨by omega, step_range now store key entry (by omega)⟩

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

/-- Under the count range, the transition has the reply and error of the landed explicit
XADD, and the store that landed XTRIM MAXLEN would leave after it. -/
theorem step_eq_xadd_xtrim (now : UInt64) (store : Store) (key : Key) {maxlen : Nat}
    (entry : Entry) (h : maxlen < 2 ^ 63) :
    AddMaxLen.step now store (.xaddMaxLen key maxlen entry) =
      match Stream.step store (.xadd key entry) with
      | (.ok reply, mid) => (.ok reply, (Trim.step now mid (.xtrimMaxLen key maxlen)).2)
      | (.error reason, _) => (.error reason, store) := by
  rcases step_cases now store key maxlen entry with
    ⟨hr, e⟩ | ⟨-, hz, e⟩ | ⟨-, hz, hg, e⟩ | ⟨v, -, hz, hs, hf, e⟩ | ⟨v, -, hz, hs, hf, ha, e⟩ |
      ⟨old, -, found, advance, e⟩ <;> rw [e]
  · omega
  · simp [Stream.step, Stream.execute, hz]; rfl
  · simp [Stream.step, Stream.execute, hz, hg]; rfl
  · simp [Stream.step, Stream.execute, hz, getStream, hs, hf, ok_bind]; rfl
  · have hge : (compare v.lastGenerated entry.id).isGE = true := by
      cases hc : compare v.lastGenerated entry.id <;> simp_all [Ordering.isGE]
    simp [Stream.step, Stream.execute, hz, getStream, hs, hf, hge, ok_bind]; rfl
  · rw [xadd_ok found advance]
    simp only
    have mid := write_same store key (some (.stream ((old.getD .empty).append entry)))
    by_cases hl : maxlen < ((old.getD .empty).append entry).entries.length
    · rw [Trim.step_xtrim now h mid hl, write_write]
    · rw [Trim.step_xtrim_noop now h mid (by omega),
        Stream.Value.trimMaxLen_of_le (by omega)]

/-! ## Invariants and later observations -/

private theorem write_valid {store : Store} {key : Key} {value : Stream.Value}
    (valid : Generated.StreamsValid store) (hv : value.Valid) :
    Generated.StreamsValid (store.write key (some (.stream value))) := by
  intro k v hk
  simp only [Store.write] at hk
  split at hk
  · cases hk; exact hv
  · exact valid k v hk

theorem step_valid (now : UInt64) {store : Store} (key : Key) (maxlen : Nat) (entry : Entry)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (AddMaxLen.step now store (.xaddMaxLen key maxlen entry)).2 := by
  rcases step_cases now store key maxlen entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ | ⟨-, -, -, -, -, -, e⟩ |
      ⟨old, -, found, advance, e⟩ <;> rw [e]
  all_goals try exact valid
  have base : (old.getD .empty).Valid := by
    cases old with
    | none => exact Stream.Value.valid_empty
    | some v => exact valid key v (stored_of_getStream found)
  exact write_valid valid (Stream.Value.valid_trimMaxLen
    (Stream.Value.valid_append base (Generated.nonzero_of_advance advance) advance) maxlen)

theorem step_other (now : UInt64) (store : Store) {key k : Key} (maxlen : Nat) (entry : Entry)
    (hk : k ≠ key) :
    (AddMaxLen.step now store (.xaddMaxLen key maxlen entry)).2 k = store k := by
  rcases step_cases now store key maxlen entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ | ⟨-, -, -, -, -, -, e⟩ |
      ⟨old, -, -, -, e⟩ <;> rw [e]
  simp [Store.write, hk]

theorem step_ok_key (now : UInt64) {store : Store} {key : Key} {maxlen : Nat} {entry : Entry}
    {reply : Reply}
    (hok : (AddMaxLen.step now store (.xaddMaxLen key maxlen entry)).1 = .ok reply) :
    reply = entry.id.reply ∧ ∃ value,
      (AddMaxLen.step now store (.xaddMaxLen key maxlen entry)).2 key = some (.stream value) ∧
      value.lastGenerated = entry.id ∧ value.entries.length ≤ maxlen ∧
      (0 < maxlen → value.entries.getLast? = some entry) := by
  rcases step_cases now store key maxlen entry with
    ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, -, -, e⟩ | ⟨-, -, -, -, -, -, e⟩ |
      ⟨old, -, -, -, e⟩ <;> rw [e] at hok ⊢ <;> cases hok
  refine ⟨rfl, _, write_same _ _ _, rfl, ?_, appendTrim_getLast _ _⟩
  rw [appendTrim_length]; omega

/-- A later explicit XADD on a stream at `key` checks its ID against the stored
last-generated ID. -/
theorem xadd_after {store : Store} {key : Key} {value : Stream.Value} {entry : Entry}
    (stored : store key = some (.stream value))
    (advance : compare value.lastGenerated entry.id = .lt) :
    Stream.step store (.xadd key entry) =
      (.ok entry.id.reply, store.write key (some (.stream (value.append entry)))) :=
  xadd_ok (old := some value) (by simp [getStream, stored]) advance

theorem xadd_after_stale {store : Store} {key : Key} {value : Stream.Value} {entry : Entry}
    (stored : store key = some (.stream value)) (nonzero : entry.id ≠ ID.min)
    (stale : compare value.lastGenerated entry.id ≠ .lt) :
    Stream.step store (.xadd key entry) = (.error .streamIDExhausted, store) ∨
      Stream.step store (.xadd key entry) = (.error .streamIDNotIncreasing, store) := by
  by_cases hf : value.lastGenerated = ID.max
  · left; simp [Stream.step, Stream.execute, nonzero, getStream, stored, hf, ok_bind]; rfl
  · right
    have hge : (compare value.lastGenerated entry.id).isGE = true := by
      cases hc : compare value.lastGenerated entry.id <;> simp_all [Ordering.isGE]
    simp [Stream.step, Stream.execute, nonzero, getStream, stored, hf, hge, ok_bind]; rfl

end Silmaril.Proofs.Servers.Redis.Data.Stream.AddMaxLen
