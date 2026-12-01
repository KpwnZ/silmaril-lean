module

public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
import Silmaril.Servers.Redis.Data.Thms
import Silmaril.Servers.Redis.Lifetime.Expiry.Thms
import Silmaril.Servers.Redis.Lifetime.Thms
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Basic
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Handlers
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Delete

public section

namespace Silmaril.Proofs.Servers.Redis.Data.ClockedStore

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Lifetime (Millis ExpiryCheck maxMillis)
open Silmaril.Servers.Redis.Lifetime.Expiry (Setter Guard Query)
open Silmaril.Servers.Redis.Data (Limits Store)
open Silmaril.Servers.Redis.Data.ClockedStore

open Silmaril.Servers

private def embedEntry (entry : Redis.Lifetime.Entry) : Entry :=
  ⟨Redis.Data.Legacy.embedValue entry.value, entry.deadline⟩

@[simp] private theorem embed_entries (db : Redis.Lifetime.Database) (key : Key) :
    (embedLifetime db).entries key = (db.entries key).map embedEntry := rfl

private theorem embed_write (db : Redis.Lifetime.Database) (key : Key) (entry : Option Redis.Lifetime.Entry) :
    embedLifetime (db.write key entry) = (embedLifetime db).write key (entry.map embedEntry) := by
  simp only [embedLifetime, Redis.Lifetime.Database.write, Database.write, Database.mk.injEq, true_and]
  funext k
  by_cases hk : k = key <;> simp only [hk, ↓reduceIte]; rfl

private theorem embed_filter (entries : Option Redis.Lifetime.Entry) (check : ExpiryCheck) (now : Millis) :
    (entries.filter (fun entry => !entry.expired check now)).map embedEntry =
      (entries.map embedEntry).filter (fun entry => !Redis.Lifetime.deadlineExpired entry.deadline check now) := by
  cases entries with
  | none => rfl
  | some entry =>
    simp only [Option.map_some, Option.filter, Redis.Lifetime.Entry.expired]
    change (if !Redis.Lifetime.deadlineExpired entry.deadline check now then some entry else none).map embedEntry = _
    split <;> simp_all [embedEntry]

private theorem embed_cleanup (db : Redis.Lifetime.Database) (check : ExpiryCheck) (key : Key) :
    embedLifetime (db.cleanup check key) = (embedLifetime db).cleanup check key := by
  rw [Redis.Lifetime.Database.cleanup, embed_write, embed_filter]
  rfl

@[simp] theorem embedLifetime_store (db : Redis.Lifetime.Database) :
    (embedLifetime db).store = Redis.Data.Legacy.embedStore db.store := by
  funext k
  cases h : db.entries k <;> simp [Database.store, Redis.Data.Legacy.embedStore, Redis.Lifetime.Database.store, h, embedEntry]

@[simp] private theorem embed_deadline (db : Redis.Lifetime.Database) (key : Key) :
    (embedLifetime db).deadline key = (db.entries key).bind Redis.Lifetime.Entry.deadline := by
  cases h : db.entries key <;> simp [Database.deadline, h, embedEntry]

theorem embedLifetime_advance (db : Redis.Lifetime.Database) (now : Millis) :
    (embedLifetime db).advance now = embedLifetime (db.advance now) := by
  change (if db.now.val ≤ now.val then _ else _) = _
  unfold Redis.Lifetime.Database.advance
  split <;> rfl

theorem embedLifetime_sample (db : Redis.Lifetime.Database) (key : Key) :
    (embedLifetime db).sample key = embedLifetime (db.cleanup .active key) :=
  (embed_cleanup db .active key).symm

private theorem applyExpiry_agrees (db : Redis.Lifetime.Database) (key : Key) (when : Int) (guard : Guard) :
    applyExpiry (embedLifetime db) key when guard =
      let result := db.applyExpiry key when (guard.allows when)
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  by_cases bounded : when.toNat ≤ maxMillis
  · simp only [applyExpiry, Redis.Lifetime.Database.applyExpiry, bounded, ↓reduceDIte, ← embed_cleanup, embed_entries]
    cases h : (db.cleanup .lookup key).entries key with
    | none => simp [embedLifetimeReply]
    | some entry =>
      by_cases allowed : guard.allows when entry.deadline = true
      · have hnow : (embedLifetime (db.cleanup .lookup key)).now = (db.cleanup .lookup key).now := rfl
        by_cases due : when ≤ ((db.cleanup .lookup key).now.val : Int) <;>
          simp only [Option.map_some, embedEntry, allowed, hnow, due, ↓reduceIte, embedLifetimeReply,
            embed_write, Option.map_none]
      · simp [embedEntry, embedLifetimeReply, allowed]
  · simp [applyExpiry, Redis.Lifetime.Database.applyExpiry, bounded, embedLifetimeReply]

private theorem queryExpiry_agrees (db : Redis.Lifetime.Database) (key : Key) (absolute : Bool)
    (format : Nat → Nat) : queryExpiry (embedLifetime db) key absolute format =
      let result := db.queryExpiry key absolute format
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  simp only [queryExpiry, Redis.Lifetime.Database.queryExpiry, ← embed_cleanup, embed_entries]
  cases h : (db.cleanup .lookup key).entries key with
  | none => rfl
  | some entry => obtain ⟨_, deadline⟩ := entry; cases deadline <;> rfl

private theorem persist_agrees (db : Redis.Lifetime.Database) (key : Key) :
    persist (embedLifetime db) key =
      let result := Redis.Lifetime.step db (.persist key)
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  simp only [persist, Redis.Lifetime.step, ← embed_cleanup, embed_entries]
  cases h : (db.cleanup .lookup key).entries key with
  | none => rfl
  | some entry =>
    obtain ⟨value, deadline⟩ := entry
    cases deadline <;> simp [embedEntry, embedLifetimeReply, embed_write]

private theorem setExpiry_agrees (db : Redis.Lifetime.Database) (key : Key) (setter : Setter)
    (argument : Bytes) (options : List Bytes) : setExpiry (embedLifetime db) key setter argument options =
      let result := Redis.Lifetime.Expiry.step db (.setExpiry setter key argument options)
      (embedExpiryReply result.1, embedLifetime result.2) := by
  cases ho : Redis.Lifetime.Expiry.parseOptions options with
  | error reason => simp [setExpiry, Redis.Lifetime.Expiry.step, ho, embedExpiryReply]
  | ok guard =>
    cases ha : Redis.Lifetime.parseMilliseconds argument with
    | none => simp [setExpiry, Redis.Lifetime.Expiry.step, ho, ha, embedExpiryReply, embedLifetimeReply]
    | some number =>
      cases hm : setter.milliseconds number with
      | none => simp [setExpiry, Redis.Lifetime.Expiry.step, ho, ha, hm, embedExpiryReply, embedLifetimeReply]
      | some ms =>
        simpa [setExpiry, Redis.Lifetime.Expiry.step, ho, ha, hm, embedExpiryReply, embedLifetime] using
          applyExpiry_agrees db key (setter.base db.now + ms) guard

private def restoreCore (db : Redis.Lifetime.Database) (command : Redis.Command) (store : Store) : Database :=
  ⟨db.now, fun k => (store k).map fun v => ⟨v, Redis.Lifetime.coreDeadline command db k⟩⟩

private theorem coreResult_agrees (limits : Limits) (db : Redis.Lifetime.Database) (command : Redis.Command) :
    (let result := Redis.step db.store command
     (embedLifetimeReply (Redis.Lifetime.Reply.ofCore result.1),
      embedLifetime { db with entries := (fun k =>
        (result.2 k).map fun value => ⟨value, Redis.Lifetime.coreDeadline command db k⟩) })) =
    let result := Redis.Data.step limits (embedLifetime db).store (Redis.Data.Legacy.embedCommand command)
    (result.1.mapError .data, restoreCore db command result.2) := by
  rw [embedLifetime_store, Redis.Data.Legacy.step_agrees]
  simp only [Prod.mk.injEq]
  constructor
  · generalize (Redis.step db.store command).1 = reply
    cases reply with
    | error reason => cases reason; rfl
    | _ => rfl
  · apply congrArg (Database.mk db.now)
    funext k
    let next := (Redis.step db.store command).2
    change ((next k).map _).map _ = ((next k).map _).map _
    cases next k <;> rfl

private theorem coreAt_agrees (limits : Limits) (db : Redis.Lifetime.Database) (key : Key)
    (command : Redis.Command) (request : ValueCommand)
    (keys : Redis.Lifetime.coreKeys command = [key])
    (typed : Redis.Data.Legacy.embedCommand command = request.toData key)
    (reached : request.reachesLookup = true)
    (metadata : ∀ k, Redis.Lifetime.coreDeadline command (db.cleanup .lookup key) k =
      if k = key ∧ request.clearsDeadline = true then none
      else (db.cleanup .lookup key).entries k |>.bind Redis.Lifetime.Entry.deadline) :
    stepValue limits (embedLifetime db) key request =
      let result := Redis.Lifetime.stepCore db command
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  simp only [Redis.Lifetime.stepCore, keys, List.foldl_cons, List.foldl_nil]
  rw [coreResult_agrees limits, typed]
  simp only [stepValue, reached, ↓reduceIte, ← embed_cleanup, applyHandler, Prod.mk.injEq, true_and]
  let current := db.cleanup .lookup key
  let next := (Redis.Data.step limits (embedLifetime current).store (request.toData key)).2
  change (embedLifetime current).replaceValue key (next key) request.clearsDeadline =
    restoreCore current command next
  apply congrArg (Database.mk current.now)
  funext other
  by_cases same : other = key
  · subst other
    simp [embed_deadline, metadata, current]
  · have hnext : next other = (embedLifetime current).store other :=
      handler_frame limits _ key other request same
    change ((embedLifetime current).write key _).entries other =
      (next other).map (fun v => ⟨v, Redis.Lifetime.coreDeadline command current other⟩)
    rw [write_other _ _ _ _ same, hnext, embed_entries, embedLifetime_store]
    have hm : Redis.Lifetime.coreDeadline command current other =
        (current.entries other).bind Redis.Lifetime.Entry.deadline := by
      simpa [same] using metadata other
    rw [hm]
    cases h : current.entries other <;>
      simp [embedEntry, Redis.Data.Legacy.embedStore, Redis.Lifetime.Database.store, h]

private def legacyCleanKeys (db : Redis.Lifetime.Database) (keys : List Key) : Redis.Lifetime.Database :=
  keys.foldl (fun current key => current.cleanup .lookup key) db

private theorem legacyCleanKeys_now (db : Redis.Lifetime.Database) (keys : List Key) :
    (legacyCleanKeys db keys).now = db.now := by
  induction keys generalizing db with
  | nil => rfl
  | cons key keys ih => exact ih (db.cleanup .lookup key)

private theorem legacyCleanKeys_entries (db : Redis.Lifetime.Database) (keys : List Key) (probe : Key) :
    (legacyCleanKeys db keys).entries probe =
      if probe ∈ keys then db.visibleAt db.now probe else db.entries probe := by
  induction keys generalizing db with
  | nil => simp [legacyCleanKeys]
  | cons key keys ih =>
    change (legacyCleanKeys (db.cleanup .lookup key) keys).entries probe = _
    rw [ih]
    have hv : (db.cleanup .lookup key).visibleAt (db.cleanup .lookup key).now = db.visibleAt db.now :=
      Redis.Lifetime.lookup_cleanup_visibleAt db key db.now (Nat.le_refl _)
    rw [hv]
    by_cases hm : probe ∈ keys
    · simp [hm]
    · by_cases same : probe = key
      · subst probe
        simp [Redis.Lifetime.Database.cleanup, Redis.Lifetime.Database.write, Redis.Lifetime.Database.visibleAt]
      · simp [hm, same, Redis.Lifetime.Database.cleanup, Redis.Lifetime.Database.write]

private theorem embed_visible (db : Redis.Lifetime.Database) (key : Key) :
    (embedLifetime db).visible key = (db.visibleAt db.now key).map embedEntry :=
  (embed_filter (db.entries key) .lookup db.now).symm

private theorem database_eq {left right : Database} (time : left.now = right.now)
    (entries : left.entries = right.entries) : left = right := by
  cases left
  cases right
  exact Database.mk.injEq .. |>.mpr ⟨time, entries⟩

private theorem coreDel_agrees (limits : Limits) (db : Redis.Lifetime.Database) (key : Key)
    (more : List Key) : step limits (embedLifetime db) (.del key more) =
      let result := Redis.Lifetime.stepCore db (.del key more)
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  let keys := key :: more
  let current := legacyCleanKeys db keys
  change _ = (let result := Redis.step current.store (.del key more)
    (embedLifetimeReply (Redis.Lifetime.Reply.ofCore result.1),
      embedLifetime { current with entries := (fun k =>
        (result.2 k).map fun v => ⟨v, Redis.Lifetime.coreDeadline (.del key more) current k⟩) }))
  rw [coreResult_agrees limits]
  have hlookup : ∀ k ∈ keys, (embedLifetime current).store k = (embedLifetime db).logicalStore k := by
    intro k hm
    have hc := legacyCleanKeys_entries db keys k
    simp only [hm, ↓reduceIte] at hc
    simp only [Database.store, Database.logicalStore, embed_entries, embed_visible]
    rw [show current.entries k = db.visibleAt db.now k from hc]
  simp only [step, Redis.Data.Legacy.embedCommand, Redis.Data.step, Redis.Data.execute,
    Except.mapError, Prod.mk.injEq]
  rw [deleteKeys_count _ _ (key :: more) hlookup]
  refine ⟨rfl, database_eq ?_ ?_⟩
  · exact (step_now limits _ (.del key more)).trans (legacyCleanKeys_now db keys).symm
  · funext k
    rw [deleteKeys_entries]
    simp only [restoreCore, data_delete_store]
    by_cases hm : k ∈ keys
    · simp [show k ∈ key :: more from hm]
    · have hc : current.entries k = db.entries k := by
        simpa only [hm, ↓reduceIte] using legacyCleanKeys_entries db keys k
      simp only [show k ∉ key :: more from hm, ↓reduceIte, Redis.Lifetime.coreDeadline,
        Database.store, embed_entries, hc]
      cases db.entries k <;> rfl

theorem stepCore_agrees (limits : Limits) (db : Redis.Lifetime.Database) (command : Redis.Command) :
    step limits (embedLifetime db) (Command.ofCore command) =
      let result := Redis.Lifetime.stepCore db command
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  cases command with
  | del key more => exact coreDel_agrees limits db key more
  | get key => exact coreAt_agrees limits db key (.get key) .get rfl rfl rfl (by simp [ValueCommand.clearsDeadline, Redis.Lifetime.coreDeadline])
  | set key value => exact coreAt_agrees limits db key (.set key value) (.set value) rfl rfl rfl (by simp [ValueCommand.clearsDeadline, Redis.Lifetime.coreDeadline])
  | lpush key value more => exact coreAt_agrees limits db key (.lpush key value more) (.lpush value more) rfl rfl rfl (by simp [ValueCommand.clearsDeadline, Redis.Lifetime.coreDeadline])
  | lpop key => exact coreAt_agrees limits db key (.lpop key) .lpop rfl rfl rfl (by simp [ValueCommand.clearsDeadline, Redis.Lifetime.coreDeadline])

theorem stepExpiry_agrees (limits : Limits) (db : Redis.Lifetime.Database)
    (command : Redis.Lifetime.Expiry.Command) :
    step limits (embedLifetime db) (Command.ofExpiry command) =
      let result := Redis.Lifetime.Expiry.step db command
      (embedExpiryReply result.1, embedLifetime result.2) := by
  cases command with
  | core command => exact stepCore_agrees limits db command
  | setExpiry setter key argument opts => exact setExpiry_agrees db key setter argument opts
  | query q key =>
    cases q <;> first
      | exact queryExpiry_agrees db key false Redis.Lifetime.Expiry.roundSeconds
      | exact queryExpiry_agrees db key false id
      | exact queryExpiry_agrees db key true Redis.Lifetime.Expiry.roundSeconds
      | exact queryExpiry_agrees db key true id
  | persist key => exact persist_agrees db key

theorem stepLifetime_agrees (limits : Limits) (db : Redis.Lifetime.Database)
    (command : Redis.Lifetime.Command) :
    step limits (embedLifetime db) (Command.ofLifetime command) =
      let result := Redis.Lifetime.step db command
      (embedLifetimeReply result.1, embedLifetime result.2) := by
  rw [Command.ofLifetime, stepExpiry_agrees, Redis.Lifetime.Expiry.step_ofLifetime]
  rfl

end Silmaril.Proofs.Servers.Redis.Data.ClockedStore
