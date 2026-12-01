module

public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Basic
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Handlers
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Delete
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Legacy

public section

namespace Silmaril.Servers.Redis.Data.ClockedStore

open Lifetime (Millis maxMillis)
open Lifetime.Expiry (Guard)

theorem advance_now (db : Database) (now : Millis) :
    (db.advance now).now.val = max db.now.val now.val :=
  Proofs.Servers.Redis.Data.ClockedStore.advance_now db now

theorem advance_mono (db : Database) (now : Millis) : db.now.val ≤ (db.advance now).now.val :=
  Proofs.Servers.Redis.Data.ClockedStore.advance_mono db now

/-- Advancing changes neither retained values nor their deadlines. -/
theorem advance_entries (db : Database) (now : Millis) : (db.advance now).entries = db.entries :=
  Proofs.Servers.Redis.Data.ClockedStore.advance_entries db now

theorem deadline_has_value (db : Database) (key : Key) (d : Millis)
    (h : db.deadline key = some d) : ∃ v, db.store key = some v :=
  Proofs.Servers.Redis.Data.ClockedStore.deadline_has_value db key d h

/-- The snapshot stays fixed through every client step. -/
theorem step_now (limits : Limits) (db : Database) (command : Command) :
    (step limits db command).2.now = db.now :=
  Proofs.Servers.Redis.Data.ClockedStore.step_now limits db command

/-- Every key outside the command's arguments retains its data and deadline. -/
theorem step_frame (limits : Limits) (db : Database) (command : Command) (other : Key)
    (h : other ∉ command.keys) : (step limits db command).2.entries other = db.entries other :=
  Proofs.Servers.Redis.Data.ClockedStore.step_frame limits db command other h

theorem lookup_at_deadline (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.entries key = some ⟨value, some deadline⟩) (same : db.now = deadline) :
    (db.cleanup .lookup key).entries key = some ⟨value, some deadline⟩ :=
  Proofs.Servers.Redis.Data.ClockedStore.lookup_at_deadline db key value deadline h same

theorem lookup_past_deadline (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.entries key = some ⟨value, some deadline⟩) (due : deadline.val < db.now.val) :
    (db.cleanup .lookup key).entries key = none :=
  Proofs.Servers.Redis.Data.ClockedStore.lookup_past_deadline db key value deadline h due

theorem sample_at_or_past_deadline (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.entries key = some ⟨value, some deadline⟩) (due : deadline.val ≤ db.now.val) :
    (db.sample key).entries key = none :=
  Proofs.Servers.Redis.Data.ClockedStore.sample_at_or_past_deadline db key value deadline h due

theorem sample_frame (db : Database) (key other : Key) (hne : other ≠ key) :
    (db.sample key).entries other = db.entries other :=
  Proofs.Servers.Redis.Data.ClockedStore.cleanup_other db .active key other hne

theorem expiry_at_or_before_now (db : Database) (key : Key) (value : Value)
    (old : Option Millis) (when : Int) (guard : Guard)
    (h : db.visible key = some ⟨value, old⟩) (bounded : when.toNat ≤ maxMillis)
    (allowed : guard.allows when old = true) (due : when ≤ (db.now.val : Int)) :
    applyExpiry db key when guard = (.ok (.integer 1), (db.cleanup .lookup key).write key none) :=
  Proofs.Servers.Redis.Data.ClockedStore.expiry_at_or_before_now db key value old when guard h bounded allowed due

/-- An accepted future assignment succeeds even if the old and proposed deadline agree. -/
theorem expiry_after_now (db : Database) (key : Key) (value : Value)
    (old : Option Millis) (when : Int) (guard : Guard)
    (h : db.visible key = some ⟨value, old⟩) (bounded : when.toNat ≤ maxMillis)
    (allowed : guard.allows when old = true) (future : (db.now.val : Int) < when) :
    applyExpiry db key when guard = (.ok (.integer 1),
      (db.cleanup .lookup key).write key (some ⟨value, some ⟨when.toNat, bounded⟩⟩)) :=
  Proofs.Servers.Redis.Data.ClockedStore.expiry_after_now db key value old when guard h bounded allowed future

theorem deleteKeys_entries (db : Database) (keys : List Key) (probe : Key) :
    (deleteKeys db keys).2.entries probe = if probe ∈ keys then none else db.entries probe :=
  Proofs.Servers.Redis.Data.ClockedStore.deleteKeys_entries db keys probe

/-- Exact handler reply and store after the lookup, when reached. -/
theorem stepValue_store (limits : Limits) (db : Database) (key : Key) (command : ValueCommand) :
    let current := if command.reachesLookup then db.cleanup .lookup key else db
    let result := Data.step limits current.store (command.toData key)
    ((stepValue limits db key command).1, (stepValue limits db key command).2.store) =
      (result.1.mapError .data, result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepValue_store limits db key command

/-- Exact sorted-set reply and store after lookup. -/
theorem stepSorted_store (db : Database) (key : Key) (command : SortedCommand) :
    let result := Data.SortedSets.step
      (db.cleanup .lookup key).store (command.toSorted key)
    ((stepSorted db key command).1, (stepSorted db key command).2.store) =
      (result.1.mapError .data, result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepSorted_store db key command

/-- SET clears the deadline. Every other surviving value retains the deadline left by lookup. -/
theorem stepValue_deadline (limits : Limits) (db : Database) (key : Key) (command : ValueCommand) :
    let current := if command.reachesLookup then db.cleanup .lookup key else db
    let result := Data.step limits current.store (command.toData key)
    (stepValue limits db key command).2.deadline key =
      if command.clearsDeadline then none else (result.2 key).bind (fun _ => current.deadline key) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepValue_deadline limits db key command

/-- A surviving sorted set retains its deadline. Removing its last member drops the entry. -/
theorem stepSorted_deadline (db : Database) (key : Key) (command : SortedCommand) :
    let current := db.cleanup .lookup key
    let result := Data.SortedSets.step current.store (command.toSorted key)
    (stepSorted db key command).2.deadline key = (result.2 key).bind (fun _ => current.deadline key) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepSorted_deadline db key command

theorem persist_deadline (db : Database) (key : Key) : (persist db key).2.deadline key = none :=
  Proofs.Servers.Redis.Data.ClockedStore.persist_deadline db key

/-- Numeric validation failure before lookup leaves even an overdue entry retained. -/
theorem stepValue_beforeLookup (limits : Limits) (db : Database) (key : Key)
    (command : ValueCommand) (h : command.reachesLookup = false) :
    (stepValue limits db key command).2 = db :=
  Proofs.Servers.Redis.Data.ClockedStore.stepValue_beforeLookup limits db key command h

theorem stepValue_ofStore (limits : Limits) (now : Millis) (store : Store) (key : Key)
    (command : ValueCommand) :
    stepValue limits (Database.ofStore now store) key command =
      let result := Data.step limits store (command.toData key)
      (result.1.mapError .data, Database.ofStore now result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepValue_ofStore_exact limits now store key command

theorem stepSorted_ofStore (now : Millis) (store : Store) (key : Key) (command : SortedCommand) :
    stepSorted (Database.ofStore now store) key command =
      let result := Data.SortedSets.step store (command.toSorted key)
      (result.1.mapError .data, Database.ofStore now result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepSorted_ofStore_exact now store key command

/-- The count matches ordinary DEL on a store agreeing with the visible values at the supplied keys. -/
theorem deleteKeys_count (db : Database) (store : Store) (keys : List Key)
    (h : ∀ key ∈ keys, store key = db.logicalStore key) :
    (deleteKeys db keys).1 = (Data.deleteKeys store keys).1 :=
  Proofs.Servers.Redis.Data.ClockedStore.deleteKeys_count db store keys h

theorem stepDel_ofStore (limits : Limits) (now : Millis) (store : Store) (key : Key)
    (more : List Key) :
    step limits (Database.ofStore now store) (.del key more) =
      let result := Data.step limits store (.del key more)
      (result.1.mapError .data, Database.ofStore now result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepDel_ofStore limits now store key more

/-- The bridge embeds retained values, even when the lookup view hides them. -/
theorem embedLifetime_store (db : Redis.Lifetime.Database) :
    (embedLifetime db).store = Legacy.embedStore db.store :=
  Proofs.Servers.Redis.Data.ClockedStore.embedLifetime_store db

theorem embedLifetime_advance (db : Redis.Lifetime.Database) (now : Millis) :
    (embedLifetime db).advance now = embedLifetime (db.advance now) :=
  Proofs.Servers.Redis.Data.ClockedStore.embedLifetime_advance db now

theorem embedLifetime_sample (db : Redis.Lifetime.Database) (key : Key) :
    (embedLifetime db).sample key = embedLifetime (db.cleanup .active key) :=
  Proofs.Servers.Redis.Data.ClockedStore.embedLifetime_sample db key

theorem stepCore_agrees (limits : Limits) (db : Redis.Lifetime.Database) (command : Redis.Command) :
    step limits (embedLifetime db) (Command.ofCore command) =
      let result := Redis.Lifetime.stepCore db command
      (embedLifetimeReply result.1, embedLifetime result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepCore_agrees limits db command

/-- The nine expiry forms agree on reply and the complete retained state, including overdue keys. -/
theorem stepExpiry_agrees (limits : Limits) (db : Redis.Lifetime.Database)
    (command : Redis.Lifetime.Expiry.Command) :
    step limits (embedLifetime db) (Command.ofExpiry command) =
      let result := Redis.Lifetime.Expiry.step db command
      (embedExpiryReply result.1, embedLifetime result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepExpiry_agrees limits db command

theorem stepLifetime_agrees (limits : Limits) (db : Redis.Lifetime.Database)
    (command : Redis.Lifetime.Command) :
    step limits (embedLifetime db) (Command.ofLifetime command) =
      let result := Redis.Lifetime.step db command
      (embedLifetimeReply result.1, embedLifetime result.2) :=
  Proofs.Servers.Redis.Data.ClockedStore.stepLifetime_agrees limits db command

end Silmaril.Servers.Redis.Data.ClockedStore

end
