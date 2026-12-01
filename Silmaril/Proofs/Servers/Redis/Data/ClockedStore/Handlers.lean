module

public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Basic
import Silmaril.Servers.Redis.Data.SortedSets.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.ClockedStore

open Silmaril.Servers.Redis (Key)
open Silmaril.Servers.Redis.Lifetime (Millis)
open Silmaril.Servers.Redis.Data (Store Limits)
open Silmaril.Servers.Redis.Data.ClockedStore

theorem handler_frame (limits : Limits) (store : Store) (key other : Key)
    (command : ValueCommand) (hne : other ≠ key) :
    (Silmaril.Servers.Redis.Data.step limits store (command.toData key)).2 other = store other := by
  open Silmaril.Servers.Redis.Data in
  unfold Silmaril.Servers.Redis.Data.step
  generalize hx : execute limits store (command.toData key) = result
  cases result with
  | error _ => rfl
  | ok result =>
    obtain ⟨reply, next⟩ := result
    change next other = store other
    cases command <;>
      simp only [ValueCommand.toData, execute, bind, Except.bind, pure, Except.pure] at hx
    all_goals
      repeat' first
        | (solve | simp_all)
        | (solve |
            have hnext := congrArg Prod.snd (Except.ok.inj hx)
            change _ = next at hnext
            rw [← hnext]
            simp [Store.setString, Store.write, hne])
        | split at hx

private theorem sorted_frame (store : Store) (key other : Key) (command : SortedCommand)
    (hne : other ≠ key) :
    (Silmaril.Servers.Redis.Data.SortedSets.step store (command.toSorted key)).2 other = store other := by
  open Silmaril.Servers.Redis.Data.SortedSets in
  cases command with
  | zscore member => rw [SortedCommand.toSorted, zscore_step]
  | zmscore member more => rw [SortedCommand.toSorted, zmscore_step]
  | zcount lower upper => rw [SortedCommand.toSorted, zcount_store]
  | zrem member more => exact zrem_frame store key other member more hne

private theorem write_handler_result (store next : Store) (key : Key)
    (h : ∀ other, other ≠ key → next other = store other) :
    store.write key (next key) = next := by
  funext other
  by_cases same : other = key <;> simp [Store.write, same, h]

private theorem handler_beforeLookup (limits : Limits) (store : Store) (key : Key)
    (command : ValueCommand) (h : command.reachesLookup = false) :
    (Silmaril.Servers.Redis.Data.step limits store (command.toData key)).2 = store := by
  open Silmaril.Servers.Redis.Data in
  cases command with
  | getrange start stop =>
    cases hs : checkInteger start <;> cases he : checkInteger stop <;>
      simp_all [ValueCommand.reachesLookup, ValueCommand.toData, Silmaril.Servers.Redis.Data.step,
        execute, bind, Except.bind, Except.isOk, Except.toBool]
  | setrange offset value =>
    cases hi : checkInteger offset with
    | error _ =>
      simp [ValueCommand.toData, Silmaril.Servers.Redis.Data.step, execute, hi, bind, Except.bind]
    | ok _ =>
      have hn : offset < 0 := by
        simpa [ValueCommand.reachesLookup, hi, Except.isOk, Except.toBool] using h
      have err : (throw .offsetOutOfRange : Except Silmaril.Servers.Redis.Data.Error Unit) =
          .error .offsetOutOfRange := rfl
      simp [ValueCommand.toData, Silmaril.Servers.Redis.Data.step, execute, hi, hn, bind, Except.bind, err]
  | _ => contradiction

theorem stepValue_store (limits : Limits) (db : Database) (key : Key) (command : ValueCommand) :
    let current := if command.reachesLookup then db.cleanup .lookup key else db
    let result := Silmaril.Servers.Redis.Data.step limits current.store (command.toData key)
    ((stepValue limits db key command).1, (stepValue limits db key command).2.store) =
      (result.1.mapError .data, result.2) := by
  by_cases lookup : command.reachesLookup = true
  · simp only [stepValue, lookup, ↓reduceIte, applyHandler, store_replaceValue, Prod.mk.injEq, true_and]
    exact write_handler_result _ _ key (fun other => handler_frame limits _ key other command)
  · simp [stepValue, lookup, handler_beforeLookup limits db.store key command (Bool.eq_false_iff.mpr lookup)]

theorem stepSorted_store (db : Database) (key : Key) (command : SortedCommand) :
    let result := Silmaril.Servers.Redis.Data.SortedSets.step
      (db.cleanup .lookup key).store (command.toSorted key)
    ((stepSorted db key command).1, (stepSorted db key command).2.store) =
      (result.1.mapError .data, result.2) := by
  simp only [stepSorted, applyHandler, store_replaceValue, Prod.mk.injEq, true_and]
  exact write_handler_result _ _ key (fun other => sorted_frame _ key other command)

theorem stepValue_ofStore_exact (limits : Limits) (now : Millis) (store : Store) (key : Key)
    (command : ValueCommand) :
    stepValue limits (Database.ofStore now store) key command =
      let result := Silmaril.Servers.Redis.Data.step limits store (command.toData key)
      (result.1.mapError .data, Database.ofStore now result.2) := by
  by_cases lookup : command.reachesLookup = true
  · simp only [stepValue, lookup, ↓reduceIte, cleanup_ofStore, applyHandler, store_ofStore, replaceValue_ofStore]
    rw [write_handler_result store _ key (fun other => handler_frame limits store key other command)]
  · simp [stepValue, lookup, handler_beforeLookup limits store key command (Bool.eq_false_iff.mpr lookup)]

theorem stepSorted_ofStore_exact (now : Millis) (store : Store) (key : Key) (command : SortedCommand) :
    stepSorted (Database.ofStore now store) key command =
      let result := Silmaril.Servers.Redis.Data.SortedSets.step store (command.toSorted key)
      (result.1.mapError .data, Database.ofStore now result.2) := by
  rw [stepSorted_ofStore]
  dsimp only
  rw [write_handler_result store _ key (fun other => sorted_frame store key other command)]

theorem stepValue_deadline (limits : Limits) (db : Database) (key : Key) (command : ValueCommand) :
    let current := if command.reachesLookup then db.cleanup .lookup key else db
    let result := Silmaril.Servers.Redis.Data.step limits current.store (command.toData key)
    (stepValue limits db key command).2.deadline key =
      if command.clearsDeadline then none else (result.2 key).bind (fun _ => current.deadline key) := by
  by_cases lookup : command.reachesLookup = true
  · simp only [stepValue, lookup, ↓reduceIte, applyHandler, deadline_replaceValue]
  · have hf := Bool.eq_false_iff.mpr lookup
    have keep : command.clearsDeadline = false := by cases command <;> first | rfl | contradiction
    simp only [stepValue, lookup, ↓reduceIte, handler_beforeLookup limits db.store key command hf,
      keep, Bool.false_eq_true]
    cases h : db.entries key <;> simp [Database.store, Database.deadline, h]

theorem stepSorted_deadline (db : Database) (key : Key) (command : SortedCommand) :
    let current := db.cleanup .lookup key
    let result := Silmaril.Servers.Redis.Data.SortedSets.step current.store (command.toSorted key)
    (stepSorted db key command).2.deadline key = (result.2 key).bind (fun _ => current.deadline key) := by
  simp [stepSorted, applyHandler]

theorem stepValue_beforeLookup (limits : Limits) (db : Database) (key : Key)
    (command : ValueCommand) (h : command.reachesLookup = false) :
    (stepValue limits db key command).2 = db := by
  simp [stepValue, h]

theorem persist_deadline (db : Database) (key : Key) : (persist db key).2.deadline key = none := by
  unfold persist
  dsimp only
  cases h : (db.cleanup .lookup key).entries key with
  | none => simp [Database.deadline, h]
  | some entry =>
    obtain ⟨value, deadline⟩ := entry
    cases deadline <;> simp [Database.deadline, h]

end Silmaril.Proofs.Servers.Redis.Data.ClockedStore
