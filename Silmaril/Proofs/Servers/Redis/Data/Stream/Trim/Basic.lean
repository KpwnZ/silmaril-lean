module

public import Silmaril.Servers.Redis.Data.Stream.Trim.Defs
import Silmaril.Servers.Redis.Data.Stream.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Trim

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Trim

theorem trimMaxLen_length (value : Stream.Value) (maxlen : Nat) :
    (value.trimMaxLen maxlen).entries.length = min value.entries.length maxlen := by
  simp only [Value.trimMaxLen, List.length_drop]
  omega

theorem trimMaxLen_of_le {value : Stream.Value} {maxlen : Nat} (h : value.entries.length ≤ maxlen) :
    value.trimMaxLen maxlen = value := by
  have : value.entries.length - maxlen = 0 := by omega
  simp [Value.trimMaxLen, this]

theorem valid_trimMaxLen {value : Stream.Value} (h : value.Valid) (maxlen : Nat) :
    (value.trimMaxLen maxlen).Valid := by
  refine ⟨h.1.sublist (List.drop_sublist _ _), fun entry hm => h.2 entry ?_⟩
  exact (List.drop_sublist _ _).subset hm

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

theorem step_xtrim_range (now : UInt64) (store : Store) (key : Key) {maxlen : Nat}
    (h : 2 ^ 63 ≤ maxlen) :
    Trim.step now store (.xtrimMaxLen key maxlen) = (.error .invalidInteger, store) := by
  simp only [Trim.step, Trim.execute, outOfRange h, error_bind]

theorem step_xtrim_missing (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    (h : maxlen < 2 ^ 63) (missing : store key = none) :
    Trim.step now store (.xtrimMaxLen key maxlen) = (.ok (.integer 0), store) := by
  simp only [Trim.step, Trim.execute, inRange h, getStream, missing, ok_bind]
  rfl

theorem step_xtrim_wrongType (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {value : Silmaril.Servers.Redis.Data.Value} (h : maxlen < 2 ^ 63) (stored : store key = some value)
    (other : ∀ stream, value ≠ .stream stream) :
    Trim.step now store (.xtrimMaxLen key maxlen) = (.error .wrongType, store) := by
  cases value with
  | stream s => exact absurd rfl (other s)
  | _ => simp [Trim.step, Trim.execute, inRange h, getStream, stored, ok_bind, error_bind]

theorem step_xtrim_noop (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {value : Stream.Value} (h : maxlen < 2 ^ 63) (stored : store key = some (.stream value))
    (short : value.entries.length ≤ maxlen) :
    Trim.step now store (.xtrimMaxLen key maxlen) = (.ok (.integer 0), store) := by
  have hz : value.entries.length - maxlen = 0 := by omega
  simp only [Trim.step, Trim.execute, inRange h, getStream, stored, ok_bind, hz]
  rfl

theorem step_xtrim (now : UInt64) {store : Store} {key : Key} {maxlen : Nat}
    {value : Stream.Value} (h : maxlen < 2 ^ 63) (stored : store key = some (.stream value))
    (long : maxlen < value.entries.length) :
    Trim.step now store (.xtrimMaxLen key maxlen) =
      (.ok (.integer (value.entries.length - maxlen : Nat)),
        store.write key (some (.stream (value.trimMaxLen maxlen)))) := by
  have hz : (value.entries.length - maxlen = 0) = False := propext ⟨by omega, False.elim⟩
  simp only [Trim.step, Trim.execute, inRange h, getStream, stored, ok_bind, hz]
  rfl

theorem error_preserves_store {now : UInt64} {store next : Store} {command : Trim.Command}
    {reason : Error} (h : Trim.step now store command = (.error reason, next)) :
    next = store := by
  unfold Trim.step at h
  split at h
  · cases h
  · exact (Prod.mk.inj h).2.symm

/-- Every outcome of an XTRIM step is one of the cases above. -/
theorem step_xtrim_cases (now : UInt64) (store : Store) (key : Key) (maxlen : Nat) :
    Trim.step now store (.xtrimMaxLen key maxlen) = (.error .invalidInteger, store) ∨
    Trim.step now store (.xtrimMaxLen key maxlen) = (.error .wrongType, store) ∨
    Trim.step now store (.xtrimMaxLen key maxlen) = (.ok (.integer 0), store) ∨
    ∃ value, store key = some (.stream value) ∧ maxlen < value.entries.length ∧
      Trim.step now store (.xtrimMaxLen key maxlen) =
        (.ok (.integer (value.entries.length - maxlen : Nat)),
          store.write key (some (.stream (value.trimMaxLen maxlen)))) := by
  by_cases hr : maxlen < 2 ^ 63
  · cases hs : store key with
    | none => exact .inr (.inr (.inl (step_xtrim_missing now hr hs)))
    | some value =>
      cases value with
      | stream value =>
        by_cases hl : maxlen < value.entries.length
        · exact .inr (.inr (.inr ⟨value, rfl, hl, step_xtrim now hr hs hl⟩))
        · exact .inr (.inr (.inl (step_xtrim_noop now hr hs (by omega))))
      | _ => exact .inr (.inl (step_xtrim_wrongType now hr hs (fun _ h => by cases h)))
  · exact .inl (step_xtrim_range now store key (by omega))

theorem step_xtrim_lastGenerated (now : UInt64) (store : Store) (key : Key) (maxlen : Nat)
    (k : Key) :
    Generated.lastGenerated (Trim.step now store (.xtrimMaxLen key maxlen)).2 k =
      Generated.lastGenerated store k := by
  rcases step_xtrim_cases now store key maxlen with h | h | h | ⟨value, hs, -, h⟩ <;>
    rw [h]
  by_cases hk : k = key
  · subst hk; simp [Generated.lastGenerated, Store.write, hs, Stream.Value.trimMaxLen]
  · simp [Generated.lastGenerated, Store.write, hk]

private theorem write_valid {store : Store} {key : Key} {value : Stream.Value}
    (valid : Generated.StreamsValid store) (hv : value.Valid) :
    Generated.StreamsValid (store.write key (some (.stream value))) := by
  intro k v hk
  simp only [Store.write] at hk
  split at hk
  · cases hk; exact hv
  · exact valid k v hk

theorem step_xtrim_valid (now : UInt64) {store : Store} (key : Key) (maxlen : Nat)
    (valid : Generated.StreamsValid store) :
    Generated.StreamsValid (Trim.step now store (.xtrimMaxLen key maxlen)).2 := by
  rcases step_xtrim_cases now store key maxlen with h | h | h | ⟨value, hs, -, h⟩ <;>
    rw [h]
  all_goals try exact valid
  exact write_valid valid (valid_trimMaxLen (valid key value hs) maxlen)

end Silmaril.Proofs.Servers.Redis.Data.Stream.Trim
