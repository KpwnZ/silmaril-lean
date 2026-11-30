module

public import Silmaril.Servers.Redis.StringArgv.Defs
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StringArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StringArgv
open Silmaril.Servers.Redis.StringArgv.Grammar
open Silmaril.Servers.Redis.StringArgv.Internal
open Data.Strings (SetOptions)

private theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some (p := fun n => decide (word = Name.token n)) found)
  · rintro rfl
    cases name <;> decide

private theorem tag_iff (word : Bytes) (tag : Tag) :
    tag? word = some tag ↔ foldName word = tag.token := by
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some
      (p := fun t => decide (foldName word = Tag.token t)) found)
  · intro equal
    unfold tag?
    rw [equal]
    cases tag <;> decide

private theorem modifier_sound {args : List Bytes} {modifier : Modifier} {rest : List Bytes}
    (h : readModifier args = some (modifier, rest)) : ReadsModifier args modifier rest := by
  cases args with
  | nil => cases h
  | cons word tail =>
    rw [readModifier] at h
    split at h
    · rename_i tag
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .get ((tag_iff ..).mp tag)
    · rename_i tag
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .nx ((tag_iff ..).mp tag)
    · rename_i tag
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .xx ((tag_iff ..).mp tag)
    · rename_i tag
      cases tail with
      | nil => cases h
      | cons expected tail =>
        obtain ⟨rfl, rfl⟩ := Option.some.inj h
        exact .ifeq ((tag_iff ..).mp tag)
    · rename_i tag
      cases tail with
      | nil => cases h
      | cons expected tail =>
        obtain ⟨rfl, rfl⟩ := Option.some.inj h
        exact .ifne ((tag_iff ..).mp tag)
    · cases h

private theorem modifier_complete {args : List Bytes} {modifier : Modifier} {rest : List Bytes}
    (h : ReadsModifier args modifier rest) : readModifier args = some (modifier, rest) := by
  cases h <;> rename_i tag <;> simp [readModifier, (tag_iff ..).mpr tag]

private theorem options_sound {args : List Bytes} {options : SetOptions}
    (h : readOptions args = some options) : Options args options := by
  unfold readOptions at h
  split at h
  · rename_i read
    obtain rfl := Option.some.inj h
    exact .get (modifier_sound read)
  · rename_i read
    obtain rfl := Option.some.inj h
    exact .condition (modifier_sound read)
  · rename_i _ read
    split at h
    · rename_i second
      obtain rfl := Option.some.inj h
      exact .getFirst (modifier_sound read) (modifier_sound second)
    · cases h
  · rename_i _ read
    split at h
    · rename_i second
      obtain rfl := Option.some.inj h
      exact .getLast (modifier_sound read) (modifier_sound second)
    · cases h
  · cases h

private theorem options_complete {args : List Bytes} {options : SetOptions}
    (h : Options args options) : readOptions args = some options := by
  cases h with
  | get first => simp [readOptions, modifier_complete first]
  | condition first => simp [readOptions, modifier_complete first]
  | getFirst first second =>
    have read := modifier_complete second
    cases second <;> simp [readOptions, modifier_complete first, read]
  | getLast first second =>
    have read := modifier_complete second
    cases second
    simp [readOptions, modifier_complete first, read]

private theorem pairs_acc_iff (args : List Bytes) (reversed pairs : List (Key × Bytes)) :
    readPairs args reversed = some pairs ↔
      ∃ tail, Pairs args tail ∧ pairs = reversed.reverse ++ tail := by
  constructor
  · intro h
    cases args with
    | nil => exact ⟨[], .nil, by simpa [readPairs, eq_comm] using h⟩
    | cons key tail =>
      cases tail with
      | nil => cases h
      | cons value args =>
        rw [readPairs, pairs_acc_iff] at h
        obtain ⟨more, grammar, rfl⟩ := h
        exact ⟨(key, value) :: more, .cons grammar, by simp [List.reverse_cons, List.append_assoc]⟩
  · rintro ⟨tail, grammar, rfl⟩
    induction grammar generalizing reversed with
    | nil => simp [readPairs]
    | cons _ ih => simpa [readPairs, List.reverse_cons, List.append_assoc] using ih (_ :: reversed)
termination_by args.length

private theorem pairs_iff {args : List Bytes} {pairs : List (Key × Bytes)} :
    readPairs args [] = some pairs ↔ Pairs args pairs := by
  simp [pairs_acc_iff]

private theorem msetnx_sound {key value : Bytes} {args : List Bytes} {request : Data.Strings.Command}
    (h : (match readPairs args [] with
      | some pairs => Except.ok (.msetnx key value pairs)
      | none => Except.error (.wrongArity .msetnx) : Except Error Data.Strings.Command) = .ok request) :
    Arguments .msetnx (key :: value :: args) request := by
  split at h
  · rename_i read
    obtain rfl := Except.ok.inj h
    exact .msetnx (pairs_iff.mp read)
  · cases h

private theorem set_sound {key value : Bytes} {args : List Bytes} {request : Data.Strings.Command}
    (h : (match readOptions args with
      | some options => Except.ok (.set key value options)
      | none => Except.error Error.setOptions : Except Error Data.Strings.Command) = .ok request) :
    Arguments .set (key :: value :: args) request := by
  split at h
  · rename_i read
    obtain rfl := Except.ok.inj h
    exact .set (options_sound read)
  · cases h

private theorem args_sound {name : Name} {args : List Bytes} {request : Data.Strings.Command}
    (h : decodeArgs name args = .ok request) : Arguments name args request := by
  unfold decodeArgs at h
  split at h
  all_goals first
    | obtain rfl := Except.ok.inj h
      constructor
    | exact msetnx_sound h
    | exact set_sound h
    | cases h

private theorem args_complete {name : Name} {args : List Bytes} {request : Data.Strings.Command}
    (h : Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | msetnx pairs => simp [decodeArgs, pairs_iff.mpr pairs]
  | @set key value args options parsed =>
    cases args with
    | nil => have impossible := options_complete parsed; cases impossible
    | cons => simp [decodeArgs, options_complete parsed]
  | _ => rfl

theorem decode_iff (argv : List Bytes) (request : Data.Strings.Command) :
    decode argv = .ok request ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word args =>
      rw [decode]
      split
      · simp
      · rename_i found
        exact fun h => .command ((name_iff ..).mp found) (args_sound h)
  · rintro ⟨name, args⟩
    simp [decode, (name_iff ..).mpr name, args_complete args]

theorem driveFrame_executed_iff (store : Data.Store) (bytes rest : Bytes)
    (request : Data.Strings.Command) (reply : Data.Response) (next : Data.Store) :
    driveFrame store bytes = (.ok (.executed request reply, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        Data.Strings.step store request = (reply, next) := by
  constructor
  · unfold driveFrame
    split
    · simp
    · rename_i argv suffix read
      split
      · simp
      · rename_i command decoded
        intro driven
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using driven
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, (decode_iff ..).mp decoded, splitAt, rfl⟩
  · rintro ⟨wire, argv, frame, parsed, splitAt, handled⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    simp [driveFrame, read, (decode_iff ..).mpr parsed, handled]

theorem driveFrame_rejected_iff (store : Data.Store) (bytes rest : Bytes)
    (reason : Error) (next : Data.Store) :
    driveFrame store bytes = (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store := by
  constructor
  · unfold driveFrame
    split
    · simp
    · rename_i argv suffix read
      split
      · rename_i error rejected
        intro h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using h
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, rejected, splitAt, rfl⟩
      · simp
  · rintro ⟨wire, argv, frame, rejected, splitAt, rfl⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    simp [driveFrame, read, rejected]

end Silmaril.Proofs.Servers.Redis.StringArgv
