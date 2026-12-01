module

public import Silmaril.Servers.Redis.Data.Stream.TrimMinID.Defs
import Silmaril.Servers.Redis.Data.Stream.Generated.Thms
import Silmaril.Servers.Redis.Data.Stream.Trim.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.TrimMinID

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.TrimMinID

/-! ## Lists -/

theorem dropWhile_eq_drop {α : Type} (p : α → Bool) :
    ∀ l : List α, l.dropWhile p = l.drop (l.takeWhile p).length
  | [] => rfl
  | a :: l => by
    by_cases h : p a
    · simp [h, dropWhile_eq_drop p l]
    · simp [h]

theorem dropWhile_eq_nil {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true) → l.dropWhile p = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.dropWhile_cons, h a (by simp), ite_true]
    exact dropWhile_eq_nil fun b hb => h b (by simp [hb])

/-- On a list sorted by `r`, a predicate closed downward along `r` holds exactly on a
prefix, so `dropWhile` keeps exactly the elements where it fails. -/
theorem dropWhile_eq_filter {α : Type} {r : α → α → Prop} {p : α → Bool}
    (down : ∀ a b, r a b → p b → p a) :
    ∀ {l : List α}, l.Pairwise r → l.dropWhile p = l.filter (fun x => !p x)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a
    · simp [ha, dropWhile_eq_filter down h.2]
    · have ha' : p a = false := by simpa using ha
      rw [List.dropWhile_cons_of_neg (by simp [ha']), List.filter_cons_of_pos (by simp [ha'])]
      congr 1
      refine (List.filter_eq_self.mpr fun b hb => ?_).symm
      cases hp : p b
      · rfl
      · exact absurd (down a b (h.1 b hb) hp) ha

theorem takeWhile_eq_filter {α : Type} {r : α → α → Prop} {p : α → Bool}
    (down : ∀ a b, r a b → p b → p a) :
    ∀ {l : List α}, l.Pairwise r → l.takeWhile p = l.filter p
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a
    · simp [ha, takeWhile_eq_filter down h.2]
    · simp only [List.takeWhile_cons, ha, List.filter_cons]
      refine (List.filter_eq_nil_iff.mpr fun b hb hp => ?_).symm
      exact ha (down a b (h.1 b hb) hp)

/-! ## IDs -/

theorem below_iff (id cutoff : ID) : id.below cutoff = true ↔ compare id cutoff = .lt := by
  simp [ID.below]

theorem not_below_min (id : ID) : id.below ID.min = false := by
  cases h : id.below ID.min
  · rfl
  · rw [below_iff, Generated.compare_lt_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact absurd h (UInt64.not_lt_zero)
    · exact absurd h (UInt64.not_lt_zero)

theorem below_trans {a b c : ID} (hab : compare a b = .lt) (hbc : b.below c = true) :
    a.below c = true := by
  rw [below_iff] at hbc ⊢
  exact Std.TransCmp.lt_trans hab hbc

theorem below_of_le_of_lt {a b c : ID} (hab : (compare a b).isLE) (hbc : compare b c = .lt) :
    a.below c = true := by
  rw [below_iff]
  exact Std.TransCmp.lt_of_isLE_of_lt hab hbc

/-! ## Values -/

private abbrev pred (cutoff : ID) : Entry → Bool := (·.id.below cutoff)

private theorem down (cutoff : ID) :
    ∀ a b : Entry, compare a.id b.id = .lt → pred cutoff b → pred cutoff a :=
  fun _ _ hab hb => below_trans hab hb

theorem trimMinID_eq_filter {value : Stream.Value} (h : value.Valid) (cutoff : ID) :
    (value.trimMinID cutoff).entries = value.entries.filter (fun e => !e.id.below cutoff) :=
  dropWhile_eq_filter (down cutoff) h.1

theorem mem_trimMinID {value : Stream.Value} (h : value.Valid) (cutoff : ID) (entry : Entry) :
    entry ∈ (value.trimMinID cutoff).entries ↔
      entry ∈ value.entries ∧ compare entry.id cutoff ≠ .lt := by
  rw [trimMinID_eq_filter h, List.mem_filter]
  simp [ID.below]

theorem minIDRemoved_eq_takeWhile (value : Stream.Value) (cutoff : ID) :
    value.minIDRemoved cutoff = (value.entries.takeWhile (·.id.below cutoff)).length := by
  have hsplit := congrArg List.length
    (List.takeWhile_append_dropWhile (p := (·.id.below cutoff)) (l := value.entries))
  simp only [List.length_append] at hsplit
  simp only [Value.minIDRemoved, Value.trimMinID]
  omega

theorem minIDRemoved_eq_countP {value : Stream.Value} (h : value.Valid) (cutoff : ID) :
    value.minIDRemoved cutoff = value.entries.countP (·.id.below cutoff) := by
  rw [minIDRemoved_eq_takeWhile, takeWhile_eq_filter (down cutoff) h.1, List.countP_eq_length_filter]

theorem trimMinID_eq_trimMaxLen (value : Stream.Value) (cutoff : ID) :
    value.trimMinID cutoff =
      value.trimMaxLen (value.entries.length - value.minIDRemoved cutoff) := by
  have hle : value.minIDRemoved cutoff ≤ value.entries.length := by
    simp only [Value.minIDRemoved]; omega
  have hk : value.entries.length - (value.entries.length - value.minIDRemoved cutoff) =
      value.minIDRemoved cutoff := by omega
  show _ = { value with entries := value.entries.drop (
    value.entries.length - (value.entries.length - value.minIDRemoved cutoff)) }
  rw [hk, minIDRemoved_eq_takeWhile]
  simp [Value.trimMinID, dropWhile_eq_drop]

theorem trimMinID_min (value : Stream.Value) : value.trimMinID ID.min = value := by
  have : value.entries.dropWhile (·.id.below ID.min) = value.entries := by
    cases hs : value.entries with
    | nil => rfl
    | cons a l => simp [not_below_min]
  simp [Value.trimMinID, this]

theorem trimMinID_of_not_below {value : Stream.Value} {cutoff : ID}
    (h : ∀ entry ∈ value.entries, compare entry.id cutoff ≠ .lt) :
    value.trimMinID cutoff = value := by
  have : value.entries.dropWhile (·.id.below cutoff) = value.entries := by
    cases hs : value.entries with
    | nil => rfl
    | cons a l =>
      have ha : a.id.below cutoff = false := by
        cases hb : a.id.below cutoff
        · rfl
        · exact absurd ((below_iff _ _).mp hb) (h a (by simp [hs]))
      simp [ha]
  simp [Value.trimMinID, this]

theorem trimMinID_of_lastGenerated_lt {value : Stream.Value} (h : value.Valid) {cutoff : ID}
    (above : compare value.lastGenerated cutoff = .lt) :
    value.trimMinID cutoff = ⟨[], value.lastGenerated⟩ := by
  have hall : ∀ entry ∈ value.entries, entry.id.below cutoff = true :=
    fun entry hm => below_of_le_of_lt (h.2 entry hm).2 above
  have : value.entries.dropWhile (·.id.below cutoff) = [] :=
    dropWhile_eq_nil hall
  simp [Value.trimMinID, this]

theorem valid_trimMinID {value : Stream.Value} (h : value.Valid) (cutoff : ID) :
    (value.trimMinID cutoff).Valid := by
  have hs : (value.entries.dropWhile (·.id.below cutoff)).Sublist value.entries :=
    List.dropWhile_sublist _
  exact ⟨h.1.sublist hs, fun entry hm => h.2 entry (hs.subset hm)⟩

/-! ## Steps -/

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

theorem step_missing (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    (missing : store key = none) :
    TrimMinID.step now store (.xtrimMinID key cutoff) = (.ok (.integer 0), store) := by
  simp only [TrimMinID.step, TrimMinID.execute, getStream, missing, ok_bind]
  rfl

theorem step_wrongType (now : UInt64) {store : Store} {key : Key} (cutoff : ID)
    {value : Silmaril.Servers.Redis.Data.Value} (stored : store key = some value)
    (other : ∀ stream, value ≠ .stream stream) :
    TrimMinID.step now store (.xtrimMinID key cutoff) = (.error .wrongType, store) := by
  cases value with
  | stream s => exact absurd rfl (other s)
  | _ => simp [TrimMinID.step, TrimMinID.execute, getStream, stored]; rfl

theorem step_noop (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {value : Stream.Value} (stored : store key = some (.stream value))
    (none_removed : value.minIDRemoved cutoff = 0) :
    TrimMinID.step now store (.xtrimMinID key cutoff) = (.ok (.integer 0), store) := by
  simp only [TrimMinID.step, TrimMinID.execute, getStream, stored, ok_bind, none_removed]
  rfl

theorem step_trim (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {value : Stream.Value} (stored : store key = some (.stream value))
    (some_removed : 0 < value.minIDRemoved cutoff) :
    TrimMinID.step now store (.xtrimMinID key cutoff) =
      (.ok (.integer (value.minIDRemoved cutoff : Nat)),
        store.write key (some (.stream (value.trimMinID cutoff)))) := by
  have hz : (value.minIDRemoved cutoff = 0) = False := propext ⟨by omega, False.elim⟩
  simp only [TrimMinID.step, TrimMinID.execute, getStream, stored, ok_bind, hz]
  rfl

theorem step_cases (now : UInt64) (store : Store) (key : Key) (cutoff : ID) :
    TrimMinID.step now store (.xtrimMinID key cutoff) = (.error .wrongType, store) ∨
    TrimMinID.step now store (.xtrimMinID key cutoff) = (.ok (.integer 0), store) ∨
    ∃ value, store key = some (.stream value) ∧ 0 < value.minIDRemoved cutoff ∧
      TrimMinID.step now store (.xtrimMinID key cutoff) =
        (.ok (.integer (value.minIDRemoved cutoff : Nat)),
          store.write key (some (.stream (value.trimMinID cutoff)))) := by
  cases hs : store key with
  | none => exact .inr (.inl (step_missing now cutoff hs))
  | some value =>
    cases value with
    | stream value =>
      by_cases hl : 0 < value.minIDRemoved cutoff
      · exact .inr (.inr ⟨value, rfl, hl, step_trim now hs hl⟩)
      · exact .inr (.inl (step_noop now hs (by omega)))
    | _ => exact .inl (step_wrongType now cutoff hs (fun _ h => by cases h))

theorem error_preserves_store {now : UInt64} {store next : Store} {command : TrimMinID.Command}
    {reason : Error} (h : TrimMinID.step now store command = (.error reason, next)) :
    next = store := by
  unfold TrimMinID.step at h
  split at h
  · cases h
  · exact (Prod.mk.inj h).2.symm

theorem step_error_wrongType {now : UInt64} {store next : Store} {key : Key} {cutoff : ID}
    {reason : Error}
    (h : TrimMinID.step now store (.xtrimMinID key cutoff) = (.error reason, next)) :
    reason = .wrongType := by
  rcases step_cases now store key cutoff with e | e | ⟨_, _, _, e⟩ <;> rw [e] at h
  · cases h; rfl
  · cases h
  · cases h

theorem step_lastGenerated (now : UInt64) (store : Store) (key : Key) (cutoff : ID) (k : Key) :
    Generated.lastGenerated (TrimMinID.step now store (.xtrimMinID key cutoff)).2 k =
      Generated.lastGenerated store k := by
  rcases step_cases now store key cutoff with h | h | ⟨value, hs, -, h⟩ <;> rw [h]
  by_cases hk : k = key
  · subst hk; simp [Generated.lastGenerated, Store.write, hs, Stream.Value.trimMinID]
  · simp [Generated.lastGenerated, Store.write, hk]

private theorem write_valid {store : Store} {key : Key} {value : Stream.Value}
    (valid : Generated.StreamsValid store) (hv : value.Valid) :
    Generated.StreamsValid (store.write key (some (.stream value))) := by
  intro k v hk
  simp only [Store.write] at hk
  split at hk
  · cases hk; exact hv
  · exact valid k v hk

theorem step_valid (now : UInt64) {store : Store} (key : Key) (cutoff : ID)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (TrimMinID.step now store (.xtrimMinID key cutoff)).2 := by
  rcases step_cases now store key cutoff with h | h | ⟨value, hs, -, h⟩ <;> rw [h]
  all_goals try exact valid
  exact write_valid valid (valid_trimMinID (valid key value hs) cutoff)

/-- MINID on a stream is the MAXLEN trim that keeps the entries at or above the cutoff. -/
theorem step_eq_maxLen (now : UInt64) {store : Store} {key : Key} {cutoff : ID}
    {value : Stream.Value} (stored : store key = some (.stream value))
    (bounded : value.entries.length < 2 ^ 63) :
    TrimMinID.step now store (.xtrimMinID key cutoff) =
      Trim.step now store
        (.xtrimMaxLen key (value.entries.length - value.minIDRemoved cutoff)) := by
  have hle : value.minIDRemoved cutoff ≤ value.entries.length := by
    simp only [Value.minIDRemoved]; omega
  have hr : value.entries.length - value.minIDRemoved cutoff < 2 ^ 63 := by omega
  by_cases hl : 0 < value.minIDRemoved cutoff
  · rw [step_trim now stored hl, Trim.step_xtrim now hr stored (by omega),
      ← trimMinID_eq_trimMaxLen]
    congr 3
    omega
  · rw [step_noop now stored (by omega), Trim.step_xtrim_noop now hr stored (by omega)]

end Silmaril.Proofs.Servers.Redis.Data.Stream.TrimMinID
