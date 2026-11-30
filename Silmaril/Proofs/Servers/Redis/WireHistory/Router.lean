module

public import Silmaril.Servers.Redis.WireHistory.Defs
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.HashArgv.Thms
import Silmaril.Servers.Redis.SetArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory
open Data (Limits Response)

private theorem list_head (name : ListArgv.Name) :
    name.token.head? = some 0x4c ∨ name.token.head? = some 0x52 := by
  cases name <;> decide

private theorem hash_head (name : HashArgv.Name) :
    (ListArgv.ascii name.spelling).head? = some 0x48 := by
  cases name <;> decide

private theorem set_head (name : SetArgv.Name) :
    name.token.head? = some 0x53 := by
  cases name <;> decide

theorem names_disjoint (list : ListArgv.Name) (hash : HashArgv.Name) (set : SetArgv.Name) :
    list.token ≠ ListArgv.ascii hash.spelling ∧ list.token ≠ set.token ∧
      ListArgv.ascii hash.spelling ≠ set.token := by
  obtain h | h := list_head list <;>
    (refine ⟨?_, ?_, ?_⟩ <;> intro eq <;>
      have head := congrArg List.head? eq <;> simp only [h, hash_head, set_head] at head <;>
      cases head)

private theorem not_list_hash {word : Bytes} {hash : HashArgv.Name}
    (h : HashArgv.name? word = some hash) : ListArgv.name? word = none := by
  cases found : ListArgv.name? word with
  | none => rfl
  | some name =>
    have eq := ((ListArgv.lookup_name_iff ..).mp found).symm.trans
      ((HashArgv.lookup_name_iff ..).mp h)
    exact ((names_disjoint name hash .sadd).1 eq).elim

private theorem not_list_set {word : Bytes} {set : SetArgv.Name}
    (h : SetArgv.name? word = some set) : ListArgv.name? word = none := by
  cases found : ListArgv.name? word with
  | none => rfl
  | some name =>
    have eq := ((ListArgv.lookup_name_iff ..).mp found).symm.trans
      ((SetArgv.lookup_name_iff ..).mp h)
    exact ((names_disjoint name .hset set).2.1 eq).elim

private theorem not_hash_set {word : Bytes} {set : SetArgv.Name}
    (h : SetArgv.name? word = some set) : HashArgv.name? word = none := by
  cases found : HashArgv.name? word with
  | none => rfl
  | some name =>
    have eq := ((HashArgv.lookup_name_iff ..).mp found).symm.trans
      ((SetArgv.lookup_name_iff ..).mp h)
    exact ((names_disjoint .lpush name set).2.2 eq).elim

theorem dispatch_iff (word : Bytes) (name : Name) :
    dispatch? word = some name ↔ word = name.token := by
  constructor
  · unfold dispatch?
    split
    · rename_i list found
      rintro ⟨rfl⟩
      exact (ListArgv.lookup_name_iff ..).mp found
    · split
      · rename_i hash found
        rintro ⟨rfl⟩
        exact (HashArgv.lookup_name_iff ..).mp found
      · cases found : SetArgv.name? word with
        | none => simp
        | some set =>
          rintro ⟨rfl⟩
          exact (SetArgv.lookup_name_iff ..).mp found
  · intro token
    cases name with
    | list name =>
      have found := (ListArgv.lookup_name_iff word name).mpr token
      simp [dispatch?, found]
    | hash name =>
      have found := (HashArgv.lookup_name_iff word name).mpr token
      simp [dispatch?, found, not_list_hash found]
    | set name =>
      have found := (SetArgv.lookup_name_iff word name).mpr token
      simp [dispatch?, found, not_list_set found, not_hash_set found]

theorem dispatch_none_iff (word : Bytes) :
    dispatch? word = none ↔ ∀ name : Name, word ≠ name.token := by
  constructor
  · intro absent name token
    have found := (dispatch_iff word name).mpr token
    rw [absent] at found
    cases found
  · intro outside
    cases found : dispatch? word with
    | none => rfl
    | some name => exact (outside name ((dispatch_iff word name).mp found)).elim

theorem decode_list {word : Bytes} {name : ListArgv.Name} (h : foldName word = name.token)
    (args : List Bytes) : decode (word :: args) =
      ((ListArgv.decode (word :: args)).map ofList).mapError Error.list := by
  rw [decode, (dispatch_iff _ (.list name)).mpr h, ListArgv.decode,
    (ListArgv.lookup_name_iff ..).mpr h]

theorem decode_hash {word : Bytes} {name : HashArgv.Name}
    (h : foldName word = ListArgv.ascii name.spelling) (args : List Bytes) :
    decode (word :: args) = ((HashArgv.decode (word :: args)).map ofHash).mapError Error.hash := by
  rw [decode, (dispatch_iff _ (.hash name)).mpr h, HashArgv.decode,
    (HashArgv.lookup_name_iff ..).mpr h]

theorem decode_set {word : Bytes} {name : SetArgv.Name} (h : foldName word = name.token)
    (args : List Bytes) : decode (word :: args) =
      ((SetArgv.decode (word :: args)).map ofSet).mapError Error.set := by
  rw [decode, (dispatch_iff _ (.set name)).mpr h, SetArgv.decode,
    (SetArgv.lookup_name_iff ..).mpr h]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word args =>
      cases dispatch : dispatch? (foldName word) with
      | none => simp [decode, dispatch]
      | some family =>
        have token := (dispatch_iff ..).mp dispatch
        cases family with
        | list name =>
          rw [decode_list (name := name) token]
          cases family : ListArgv.decode (word :: args) with
          | error reason => simp [Except.map, Except.mapError]
          | ok req =>
            rintro ⟨rfl⟩
            exact .list ((ListArgv.decode_iff ..).mp family)
        | hash name =>
          rw [decode_hash (name := name) token]
          cases family : HashArgv.decode (word :: args) with
          | error reason => simp [Except.map, Except.mapError]
          | ok req =>
            rintro ⟨rfl⟩
            exact .hash ((HashArgv.decode_iff ..).mp family)
        | set name =>
          rw [decode_set (name := name) token]
          cases family : SetArgv.decode (word :: args) with
          | error reason => simp [Except.map, Except.mapError]
          | ok req =>
            rintro ⟨rfl⟩
            exact .set ((SetArgv.decode_iff ..).mp family)
  · intro h
    cases h with
    | list h =>
      cases h with
      | command token args =>
        rw [decode_list token, (ListArgv.decode_iff ..).mpr (.command token args)]
        rfl
    | hash h =>
      cases h with
      | command token args =>
        rw [decode_hash token, (HashArgv.decode_iff ..).mpr (.command token args)]
        rfl
    | set h =>
      cases h with
      | command token args =>
        rw [decode_set token, (SetArgv.decode_iff ..).mpr (.command token args)]
        rfl

private theorem framing_iff (bytes rest : Bytes) (P : List Bytes → Prop) :
    (∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧ P argv) ↔
      ∃ argv, Wire.readFrame bytes = .ok (argv, rest) ∧ P argv := by
  constructor
  · rintro ⟨wire, argv, framed, joined, valid⟩
    exact ⟨argv, (Wire.readFrame_iff ..).mpr ⟨wire, framed, joined⟩, valid⟩
  · rintro ⟨argv, framed, valid⟩
    obtain ⟨wire, framedPrefix, joined⟩ := (Wire.readFrame_iff ..).mp framed
    exact ⟨wire, argv, framedPrefix, joined, valid⟩

theorem driveFrameWith_executed_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes rest : Bytes) (choice : List Bytes) (request : Request)
    (spec : HashArgv.Response) :
    driveFrameWith limits store id bytes choice = some (.ok (.executed ⟨id, request, spec⟩, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧ Parses argv request ∧
        stepWith limits store request choice = some (spec, next) := by
  rw [framing_iff]
  simp only [← decode_iff, driveFrameWith, decodeFrame, decodeFrameWith]
  cases frame : Wire.readFrame bytes with
  | error reason => simp
  | ok parsed =>
    obtain ⟨argv, suffix⟩ := parsed
    cases decoded : decode argv with
    | error reason => simp [decoded]
    | ok req =>
      cases stepped : stepWith limits store req choice with
      | none =>
        simp [decoded, stepped]
        intro _ same
        subst request
        simp [stepped]
      | some result =>
        obtain ⟨reply, updated⟩ := result
        simp [decoded, stepped, and_assoc, and_left_comm, and_comm, eq_comm]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, stepped⟩
        · rintro ⟨rfl, rfl, same⟩
          simpa [stepped, eq_comm] using same

theorem driveFrameWith_rejected_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes rest : Bytes) (choice : List Bytes) (reason : Error) :
    driveFrameWith limits store id bytes choice = some (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
        decode argv = .error reason ∧ next = store := by
  rw [framing_iff]
  simp only [driveFrameWith, decodeFrame, decodeFrameWith]
  cases frame : Wire.readFrame bytes with
  | error failure => simp
  | ok parsed =>
    obtain ⟨argv, suffix⟩ := parsed
    cases decoded : decode argv with
    | error failure =>
      simp [decoded, and_assoc, and_left_comm, and_comm, eq_comm]
    | ok request =>
      cases stepped : stepWith limits store request choice <;> simp [decoded, stepped]

theorem driveFrameWith_blocked_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes retained : Bytes) (choice : List Bytes) (reason : Resp.FramingError) :
    driveFrameWith limits store id bytes choice = some (.error (reason, retained), next) ↔
      Wire.readFrame bytes = .error reason ∧ retained = bytes ∧ next = store := by
  unfold driveFrameWith decodeFrame decodeFrameWith
  cases frame : Wire.readFrame bytes with
  | error failure => simp [and_assoc, eq_comm]
  | ok parsed =>
    obtain ⟨argv, suffix⟩ := parsed
    cases decoded : decode argv with
    | error failure => simp [decoded]
    | ok request =>
      cases stepped : stepWith limits store request choice <;> simp [decoded, stepped]

end Silmaril.Proofs.Servers.Redis.WireHistory
