module

public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
import Silmaril.Proofs.Servers.Redis.Data.ClockedStore.Basic

public section

namespace Silmaril.Proofs.Servers.Redis.Data.ClockedStore

open Silmaril.Servers.Redis (Key)
open Silmaril.Servers.Redis.Lifetime (Millis deadlineExpired)
open Silmaril.Servers.Redis.Data (Store Limits)
open Silmaril.Servers.Redis.Data.ClockedStore

private def dataVisit (state : Nat × Store) (key : Key) : Nat × Store :=
  if (state.2 key).isSome then (state.1 + 1, state.2.write key none) else state

private theorem dataVisit_eq (state : Nat × Store) (key : Key) :
    dataVisit state key =
      (state.1 + (if (state.2 key).isSome then 1 else 0), state.2.write key none) := by
  cases h : state.2 key with
  | some value => simp [dataVisit, h]
  | none =>
    have hw : state.2.write key none = state.2 := by
      funext k
      by_cases hk : k = key <;> simp [Store.write, hk, h]
    simp [dataVisit, h, hw]

private theorem visible_write_none (db : Database) (key : Key) :
    (db.write key none).logicalStore = db.logicalStore.write key none := by
  funext k
  by_cases hk : k = key <;> simp [Database.logicalStore, Database.visible, Database.write, Store.write, hk]

private theorem data_delete_fold_store (store : Store) (keys : List Key) (count : Nat) (key : Key) :
    (keys.foldl dataVisit (count, store)).2 key = if key ∈ keys then none else store key := by
  induction keys generalizing count store with
  | nil => simp
  | cons target keys ih =>
    simp only [List.foldl_cons, dataVisit_eq, ih, List.mem_cons]
    by_cases same : key = target <;> simp [same, Store.write]

theorem data_delete_store (store : Store) (keys : List Key) (key : Key) :
    (Silmaril.Servers.Redis.Data.deleteKeys store keys).2 key =
      if key ∈ keys then none else store key :=
  data_delete_fold_store store keys 0 key

private theorem delete_fold_count (db : Database) (store : Store) (keys : List Key) (count : Nat)
    (h : ∀ key ∈ keys, store key = db.logicalStore key) :
    (keys.foldl deleteVisit (count, db)).1 = (keys.foldl dataVisit (count, store)).1 := by
  induction keys generalizing db store count with
  | nil => rfl
  | cons key keys ih =>
    have present : (store key).isSome = (db.visible key).isSome := by
      rw [h key (by simp)]
      simp [Database.logicalStore]
    simp only [List.foldl_cons, deleteVisit, dataVisit_eq, present]
    apply ih
    intro k mem
    rw [visible_write_none]
    by_cases same : k = key
    · simp [Store.write, same]
    · simp only [Store.write, same, ↓reduceIte]
      exact h k (List.mem_cons_of_mem key mem)

theorem deleteKeys_count (db : Database) (store : Store) (keys : List Key)
    (h : ∀ key ∈ keys, store key = db.logicalStore key) :
    (deleteKeys db keys).1 = (Silmaril.Servers.Redis.Data.deleteKeys store keys).1 :=
  delete_fold_count db store keys 0 h

theorem stepDel_ofStore (limits : Limits) (now : Millis) (store : Store) (key : Key)
    (more : List Key) :
    step limits (Database.ofStore now store) (.del key more) =
      let result := Silmaril.Servers.Redis.Data.step limits store (.del key more)
      (result.1.mapError .data, Database.ofStore now result.2) := by
  have eqLookup : ∀ k ∈ key :: more, store k = (Database.ofStore now store).logicalStore k := by
    intro k _
    cases hk : store k <;>
      simp [Database.logicalStore, Database.visible, Database.ofStore, deadlineExpired, hk]
  simp only [step, Silmaril.Servers.Redis.Data.step, Silmaril.Servers.Redis.Data.execute,
    Except.mapError, Prod.mk.injEq, deleteKeys_count _ store _ eqLookup, true_and]
  refine Database.mk.injEq _ _ _ _ |>.mpr ⟨step_now limits _ (.del key more), ?_⟩
  funext k
  rw [deleteKeys_entries]
  simp only [Database.ofStore, data_delete_store]
  split <;> rfl

end Silmaril.Proofs.Servers.Redis.Data.ClockedStore
