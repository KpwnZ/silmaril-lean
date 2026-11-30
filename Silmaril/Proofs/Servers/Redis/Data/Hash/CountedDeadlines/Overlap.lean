module

public import Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Hash.CountedDeadlines

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data hiding Command step
open Silmaril.Servers.Redis.Data.Hash (Field)
open Silmaril.Servers.Redis.Data.Hash.CountedDeadlines
open Silmaril.Servers.Redis.Data.Hash.Deadlines (Binding Fields Slot persistField readField runFields)

private theorem get_project (fields : Fields) (field : Bytes) :
    Hash.Counted.fieldValue fields.plainEntries field = (fields.get field).map Binding.value := by
  simp [Hash.Counted.fieldValue, Fields.plainEntries, Fields.get, Function.comp_def, Option.map_map]

private theorem persistent_get (fields : Fields) (plain : NoDeadlines (.hash fields))
    (field : Bytes) (binding : Binding) (found : fields.get field = some binding) :
    binding.deadline = none := by
  unfold Fields.get at found
  cases result : fields.entries.find? (fun e => e.1 == field) with
  | none => simp [result] at found
  | some entry =>
    have persistent := plain entry (List.mem_of_find?_eq_some result)
    simp [result] at found
    exact found ▸ persistent

private theorem read_plain (now : Nat) (fields : Fields) (plain : NoDeadlines (.hash fields))
    (field : Bytes) :
    readField now fields field = (Hash.Counted.fieldReply fields.plainEntries field, fields) := by
  rw [Hash.Counted.fieldReply, get_project]
  cases found : fields.get field with
  | none => simp [readField, found]
  | some binding => simp [readField, found, Binding.expired, persistent_get fields plain field binding found]

private theorem persist_plain (now : Nat) (fields : Fields) (plain : NoDeadlines (.hash fields))
    (field : Bytes) :
    getField now .persist fields field = (Hash.Counted.fieldReply fields.plainEntries field, fields) := by
  rw [getField, read_plain now fields plain field, Hash.Counted.fieldReply, get_project]
  cases found : fields.get field with
  | none => rfl
  | some binding =>
    simp [found, persistField, Binding.expired, persistent_get fields plain field binding found]

private theorem run_plain (now : Nat) (fields : Fields) (plain : NoDeadlines (.hash fields))
    (selected : List Bytes) :
    runFields (getField now .persist) fields selected =
      (selected.map (Hash.Counted.fieldReply fields.plainEntries), fields) := by
  induction selected with
  | nil => rfl
  | cons field more ih => simp [runFields, persist_plain now fields plain field, ih]

private theorem lookup_project (fields : Fields) (store : Store) (key : Key) :
    Hash.Counted.lookup ((Slot.hash fields).install store key) key = .ok fields.plainEntries := by
  by_cases empty : fields.plainEntries = [] <;>
    simp [Hash.Counted.lookup, Slot.install, Slot.project, Store.write, empty]

theorem hgetex_persist_overlap (now : Nat) (slot : Slot) (plain : NoDeadlines slot)
    (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    stepAt now slot (.hgetex .persist first more) store key =
      Hash.Counted.step (slot.install store key) (.hgetex key first more) := by
  cases slot with
  | other value nonHash =>
    cases value with
    | hash hash => exact (nonHash hash rfl).elim
    | string _ | list _ _ | memberSet _ | sortedSet _ | array _ | stream _ =>
      simp [stepAt, step, Hash.Counted.step, Hash.Counted.execute, Hash.Counted.lookup,
        Slot.install, Slot.project, Store.write, bind, Except.bind]
  | hash fields =>
    simp [stepAt, step, run_plain now fields plain, Hash.Counted.step, Hash.Counted.execute,
      lookup_project, bind, Except.bind, pure, Except.pure]

private theorem precheck_plain (now : Nat) (expectPresent : Bool) (fields : Fields)
    (plain : NoDeadlines (.hash fields)) (requested : List Field) :
    precheck now expectPresent fields requested =
      (requested.all (fun entry => (Hash.Counted.fieldValue fields.plainEntries entry.1).isSome ==
        expectPresent), fields) := by
  induction requested with
  | nil => rfl
  | cons entry more ih =>
    simp only [precheck, read_plain now fields plain, Hash.Counted.fieldReply, List.all_cons]
    cases Hash.Counted.fieldValue fields.plainEntries entry.1 <;> cases expectPresent <;>
      first | exact ih | rfl

private theorem check_plain (now : Nat) (condition : Hash.Counted.Condition) (fields : Fields)
    (plain : NoDeadlines (.hash fields)) (requested : List Field) :
    checkCondition now condition fields requested =
      (condition.allows fields.plainEntries requested, fields) := by
  cases condition with
  | unconditional => rfl
  | fnx => simp [checkCondition, precheck_plain now false fields plain, Hash.Counted.Condition.allows,
      Option.not_isSome]
  | fxx => simp [checkCondition, precheck_plain now true fields plain, Hash.Counted.Condition.allows]

private theorem write_plain (now : Nat) (fields : Fields) (plain : NoDeadlines (.hash fields))
    (entry : Field) :
    setField now .keepTTL fields entry = fields.put entry.1 ⟨entry.2, none⟩ := by
  cases found : fields.get entry.1 with
  | none => simp [setField, found]
  | some binding => simp [setField, found, persistent_get fields plain entry.1 binding found]

private theorem put_plain (fields : Fields) (plain : NoDeadlines (.hash fields)) (entry : Field) :
    NoDeadlines (.hash (fields.put entry.1 ⟨entry.2, none⟩)) := by
  intro old member
  rcases List.mem_cons.mp member with rfl | tail
  · rfl
  · exact plain old (List.mem_filter.mp tail).1

private theorem put_project (fields : Fields) (current : Option HashValue)
    (same : fields.plainEntries = Hash.entries current) (entry : Field) :
    (fields.put entry.1 ⟨entry.2, none⟩).plainEntries = (Hash.putField current entry).entries := by
  simp [Fields.plainEntries, Fields.put, Fields.erase, Hash.putField] at same ⊢
  rw [← same, List.filter_map]
  rfl

private theorem fold_plain (now : Nat) (fields : Fields) (plain : NoDeadlines (.hash fields))
    (current : HashValue) (same : fields.plainEntries = current.entries) (requested : List Field) :
    (requested.foldl (setField now .keepTTL) fields).plainEntries =
      (requested.foldl (fun hash entry => Hash.putField (some hash) entry) current).entries := by
  induction requested generalizing fields current with
  | nil => exact same
  | cons entry more ih =>
    simp only [List.foldl_cons, write_plain now fields plain]
    exact ih _ (put_plain fields plain entry) _ (put_project fields (some current) same entry)

theorem hsetex_keepTTL_overlap (now : Nat) (slot : Slot) (plain : NoDeadlines slot)
    (store : Store) (key : Key) (condition : Hash.Counted.Condition) (first : Field) (more : List Field) :
    stepAt now slot (.hsetex condition .keepTTL first more) store key =
      Hash.Counted.step (slot.install store key) (.hsetex key condition true first more) := by
  cases slot with
  | other value nonHash =>
    cases value with
    | hash hash => exact (nonHash hash rfl).elim
    | string _ | list _ _ | memberSet _ | sortedSet _ | array _ | stream _ =>
      simp [stepAt, step, Hash.Counted.step, Hash.Counted.execute, Hash.Counted.lookup,
        Slot.install, Slot.project, Store.write, bind, Except.bind]
  | hash fields =>
    simp only [stepAt, step, check_plain now condition fields plain, Hash.Counted.step, Hash.Counted.execute,
      lookup_project, bind, Except.bind]
    by_cases allowed : condition.allows fields.plainEntries (first :: more) = true
    · let current : Option HashValue :=
        if empty : fields.plainEntries = [] then none
        else some ⟨fields.plainEntries, empty, List.pairwise_map.mpr fields.distinct⟩
      have same : fields.plainEntries = Hash.entries current := by
        by_cases empty : fields.plainEntries = [] <;> simp [current, Hash.entries, empty]
      have lookup : Hash.lookup ((Slot.hash fields).install store key) key = .ok current := by
        by_cases empty : fields.plainEntries = [] <;>
          simp [Hash.lookup, Slot.install, Slot.project, Store.write, current, empty]
      have updated :
          ((first :: more).foldl (setField now .keepTTL) fields).plainEntries =
            (Hash.setFields current first more).entries := by
        simp only [List.foldl_cons, write_plain now fields plain, Hash.setFields]
        exact fold_plain now _ (put_plain fields plain first) _ (put_project fields current same first) more
      simp only [allowed, ↓reduceIte, Hash.execute, lookup, Except.map, bind, Except.bind,
        pure, Except.pure]
      have nonempty := (Hash.setFields current first more).nonempty
      simp only [Slot.install, Slot.project, updated, nonempty, ↓reduceDIte, Hash.writeHash]
      congr 1
      funext other
      by_cases selected : other = key <;> simp [Store.write, selected]
    · simp [allowed, pure, Except.pure]

end Silmaril.Proofs.Servers.Redis.Data.Hash.CountedDeadlines
