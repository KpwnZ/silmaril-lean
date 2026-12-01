module

public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
import Silmaril.Servers.Redis.Data.SortedSets.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.ClockedStore

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Lifetime (Millis ExpiryCheck maxMillis deadlineExpired)
open Silmaril.Servers.Redis.Lifetime.Expiry (Guard Setter)
open Silmaril.Servers.Redis.Data (Store Value Limits checkInteger)
open Silmaril.Servers.Redis.Data.ClockedStore

@[simp] theorem write_at (db : Database) (key : Key) (entry : Option Entry) :
    (db.write key entry).entries key = entry := by simp [Database.write]

@[simp] theorem write_other (db : Database) (key other : Key) (entry : Option Entry)
    (hne : other ≠ key) : (db.write key entry).entries other = db.entries other := by
  simp [Database.write, hne]

@[simp] theorem cleanup_other (db : Database) (check : ExpiryCheck) (key other : Key)
    (hne : other ≠ key) : (db.cleanup check key).entries other = db.entries other := by
  simp [Database.cleanup, hne]

@[simp] theorem cleanup_at (db : Database) (key : Key) :
    (db.cleanup .lookup key).entries key = db.visible key := by
  simp [Database.cleanup, Database.visible]

private theorem write_same (db : Database) (key : Key) : db.write key (db.entries key) = db := by
  cases db
  simp only [Database.write, Database.mk.injEq, true_and]
  funext k
  split <;> simp_all

@[simp] theorem store_ofStore (now : Millis) (store : Store) :
    (Database.ofStore now store).store = store := by
  funext k
  cases h : store k <;> simp [Database.store, Database.ofStore, h]

@[simp] theorem cleanup_ofStore (now : Millis) (store : Store) (check : ExpiryCheck) (key : Key) :
    (Database.ofStore now store).cleanup check key = Database.ofStore now store := by
  have h : ((Database.ofStore now store).entries key).filter
      (fun entry => !deadlineExpired entry.deadline check (Database.ofStore now store).now) =
      (Database.ofStore now store).entries key := by
    cases hk : store key <;> simp [Database.ofStore, hk, deadlineExpired]
  rw [Database.cleanup, h, write_same]

@[simp] theorem replaceValue_ofStore (now : Millis) (store : Store) (key : Key)
    (value : Option Value) (clear : Bool) :
    (Database.ofStore now store).replaceValue key value clear =
      Database.ofStore now (store.write key value) := by
  have h : (Database.ofStore now store).deadline key = none := by
    cases hk : store key <;> simp [Database.deadline, Database.ofStore, hk]
  have hd : (if clear then none else (Database.ofStore now store).deadline key) = none := by
    rw [h]
    split <;> rfl
  rw [Database.replaceValue, congrArg (fun deadline => value.map fun v => Entry.mk v deadline) hd]
  simp only [Database.write, Database.ofStore, Database.mk.injEq, true_and]
  funext k
  by_cases hk : k = key <;> simp [Store.write, hk]

@[simp] theorem store_replaceValue (db : Database) (key : Key) (value : Option Value) (clear : Bool) :
    (db.replaceValue key value clear).store = db.store.write key value := by
  funext k
  by_cases hk : k = key
  · subst k
    cases value <;> simp [Database.replaceValue, Database.store, Store.write]
  · simp [Database.replaceValue, Database.store, hk, Store.write]

@[simp] theorem deadline_replaceValue (db : Database) (key : Key) (value : Option Value)
    (clear : Bool) : (db.replaceValue key value clear).deadline key =
      if clear then none else value.bind (fun _ => db.deadline key) := by
  cases value <;> cases clear <;> simp [Database.replaceValue, Database.deadline]

theorem advance_now (db : Database) (now : Millis) :
    (db.advance now).now.val = max db.now.val now.val := by
  unfold Database.advance
  split <;> (try dsimp) <;> omega

theorem advance_mono (db : Database) (now : Millis) : db.now.val ≤ (db.advance now).now.val := by
  rw [advance_now]
  exact Nat.le_max_left ..

theorem advance_entries (db : Database) (now : Millis) : (db.advance now).entries = db.entries := by
  unfold Database.advance
  split <;> rfl

theorem deadline_has_value (db : Database) (key : Key) (d : Millis)
    (h : db.deadline key = some d) : ∃ v, db.store key = some v := by
  cases he : db.entries key <;> simp_all [Database.deadline, Database.store]

theorem lookup_at_deadline (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.entries key = some ⟨value, some deadline⟩) (same : db.now = deadline) :
    (db.cleanup .lookup key).entries key = some ⟨value, some deadline⟩ := by
  simp [Database.visible, h, same, deadlineExpired]

theorem sample_at_or_past_deadline (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.entries key = some ⟨value, some deadline⟩) (due : deadline.val ≤ db.now.val) :
    (db.sample key).entries key = none := by
  simp [Database.sample, Database.cleanup, h, deadlineExpired, show deadline ≤ db.now from due]

theorem lookup_past_deadline (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.entries key = some ⟨value, some deadline⟩) (due : deadline.val < db.now.val) :
    (db.cleanup .lookup key).entries key = none := by
  simp [Database.visible, h, deadlineExpired, show deadline < db.now from due]

theorem expiry_at_or_before_now (db : Database) (key : Key) (value : Value)
    (old : Option Millis) (when : Int) (guard : Guard)
    (h : db.visible key = some ⟨value, old⟩) (bounded : when.toNat ≤ maxMillis)
    (allowed : guard.allows when old = true) (due : when ≤ (db.now.val : Int)) :
    applyExpiry db key when guard = (.ok (.integer 1), (db.cleanup .lookup key).write key none) := by
  simp [applyExpiry, bounded, h, allowed, show when ≤ ((db.cleanup .lookup key).now.val : Int) from due]

theorem expiry_after_now (db : Database) (key : Key) (value : Value)
    (old : Option Millis) (when : Int) (guard : Guard)
    (h : db.visible key = some ⟨value, old⟩) (bounded : when.toNat ≤ maxMillis)
    (allowed : guard.allows when old = true) (future : (db.now.val : Int) < when) :
    applyExpiry db key when guard = (.ok (.integer 1),
      (db.cleanup .lookup key).write key (some ⟨value, some ⟨when.toNat, bounded⟩⟩)) := by
  simp [applyExpiry, bounded, h, allowed,
    show ¬ when ≤ ((db.cleanup .lookup key).now.val : Int) from Int.not_le.mpr future]

private theorem delete_fold_now (db : Database) (keys : List Key) (count : Nat) :
    (keys.foldl deleteVisit (count, db)).2.now = db.now := by
  induction keys generalizing count db with
  | nil => rfl
  | cons key keys ih => exact ih (db.write key none) _

private theorem applyExpiry_now (db : Database) (key : Key) (when : Int) (guard : Guard) :
    (applyExpiry db key when guard).2.now = db.now := by
  unfold applyExpiry
  split <;> try rfl
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem setExpiry_now (db : Database) (key : Key) (setter : Setter) (argument : Bytes)
    (options : List Bytes) : (setExpiry db key setter argument options).2.now = db.now := by
  unfold setExpiry
  split <;> try rfl
  split <;> try rfl
  split <;> first | rfl | exact applyExpiry_now ..

theorem step_now (limits : Limits) (db : Database) (command : Command) :
    (step limits db command).2.now = db.now := by
  cases command with
  | del key more => exact delete_fold_now db (key :: more) 0
  | «at» key op =>
    cases op with
    | value c => simp only [step, stepValue, applyHandler, Database.replaceValue, Database.write]; split <;> rfl
    | sorted _ => rfl
    | setExpiry setter arg opts => exact setExpiry_now db key setter arg opts
    | query q => cases q <;> rfl
    | persist => simp only [step, persist]; split <;> rfl

private theorem delete_fold_entries (db : Database) (keys : List Key) (count : Nat) (probe : Key) :
    (keys.foldl deleteVisit (count, db)).2.entries probe =
      if probe ∈ keys then none else db.entries probe := by
  induction keys generalizing db count with
  | nil => simp
  | cons key keys ih =>
    simp only [List.foldl_cons, deleteVisit, ih, List.mem_cons]
    by_cases same : probe = key
    · subst probe
      simp [Database.write]
    · simp [same]

theorem deleteKeys_entries (db : Database) (keys : List Key) (probe : Key) :
    (deleteKeys db keys).2.entries probe = if probe ∈ keys then none else db.entries probe :=
  delete_fold_entries db keys 0 probe

private theorem applyExpiry_frame (db : Database) (key other : Key) (when : Int) (guard : Guard)
    (hne : other ≠ key) : (applyExpiry db key when guard).2.entries other = db.entries other := by
  unfold applyExpiry
  split <;> try rfl
  dsimp only
  split <;> simp [hne]
  split <;> simp [hne]

private theorem setExpiry_frame (db : Database) (key other : Key) (setter : Setter) (argument : Bytes)
    (options : List Bytes) (hne : other ≠ key) :
    (setExpiry db key setter argument options).2.entries other = db.entries other := by
  unfold setExpiry
  split <;> try rfl
  split <;> try rfl
  split <;> first | rfl | exact applyExpiry_frame _ _ _ _ _ hne

theorem step_frame (limits : Limits) (db : Database) (command : Command) (other : Key)
    (h : other ∉ command.keys) : (step limits db command).2.entries other = db.entries other := by
  cases command with
  | del key more =>
    change other ∉ key :: more at h
    simp only [step, deleteKeys_entries, h, ↓reduceIte]
  | «at» key op =>
    have hne : other ≠ key := by simpa [Command.keys] using h
    cases op with
    | value c =>
      simp only [step, stepValue, applyHandler, Database.replaceValue]
      split
      · simp [hne]
      · rfl
    | sorted c => simp [step, stepSorted, applyHandler, Database.replaceValue, hne]
    | setExpiry setter arg opts => exact setExpiry_frame db key other setter arg opts hne
    | query q => cases q <;> simp [step, queryExpiry, hne]
    | persist => simp only [step, persist]; split <;> simp [hne]

theorem stepSorted_ofStore (now : Millis) (store : Store) (key : Key) (command : SortedCommand) :
    stepSorted (Database.ofStore now store) key command =
      let result := Silmaril.Servers.Redis.Data.SortedSets.step store (command.toSorted key)
      (result.1.mapError .data, Database.ofStore now (store.write key (result.2 key))) := by
  simp [stepSorted, applyHandler]

end Silmaril.Proofs.Servers.Redis.Data.ClockedStore
