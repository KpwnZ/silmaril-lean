module

public import Silmaril.Servers.Redis.SetArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SetArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SetArgv
open Silmaril.Servers.Redis.SetArgv.Grammar
open Silmaril.Servers.Redis.SetArgv.Internal (readInteger readLimits readCountedKeys)
open ListArgv (Keyword)

theorem lookup_name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some
      (p := fun candidate => decide (word = Name.token candidate)) found)
  · rintro rfl
    cases name <;> decide

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} :
    x >>= f = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

private theorem pure_ok {ε α : Type} {x y : α} :
    (pure x : Except ε α) = .ok y ↔ x = y := Iff.of_eq (Except.ok.injEq x y)

private theorem integer_iff (field : IntegerField) (word : Bytes) (value : Int) :
    readInteger field word = .ok value ↔ Integer field word value := by
  cases read : ListArgv.signed? word with
  | none => simp [readInteger, read, Integer, ← ListArgv.signed_iff]
  | some n =>
    by_cases range : field.InRange n <;>
      simp [readInteger, read, Integer, ← ListArgv.signed_iff, range] <;>
      rintro rfl <;> exact range

private theorem limits_sound {args limits} (h : readLimits args = .ok limits) :
    Limits args limits := by
  cases args with
  | nil =>
    obtain rfl := Except.ok.inj h
    exact .nil
  | cons tag args =>
    cases args with
    | nil => cases h
    | cons word tail =>
      by_cases keyword : Keyword tag "LIMIT"
      · simp only [readLimits, keyword, ↓reduceIte, bind_ok, pure_ok] at h
        obtain ⟨value, read, values, rest, rfl⟩ := h
        exact .limit keyword ((integer_iff ..).mp read) (limits_sound rest)
      · simp [readLimits, keyword, bind, Except.bind] at h
termination_by args.length

private theorem limits_iff {args limits} : readLimits args = .ok limits ↔ Limits args limits := by
  refine ⟨limits_sound, ?_⟩
  intro h
  induction h with
  | nil => rfl
  | limit tag number _ ih =>
    simp [readLimits, tag, (integer_iff ..).mpr number, ih, bind, Except.bind, pure, Except.pure]

private theorem counted_sound {number : Bytes} {args key keys limits}
    (h : readCountedKeys number args = .ok (key, keys, limits)) :
    CountedKeys (number :: args) key keys limits := by
  unfold readCountedKeys at h
  obtain ⟨n, read, h⟩ := bind_ok.mp h
  have numberGrammar := (integer_iff ..).mp read
  have positive : 1 ≤ n := numberGrammar.2
  dsimp only at h
  split at h
  · cases h
  · rename_i enough
    split at h
    · cases h
    · rename_i first more taken
      obtain ⟨values, tail, eq⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl, rfl⟩ := by simpa [Prod.mk.injEq] using pure_ok.mp eq
      have splitAt : (first :: more) ++ args.drop n.toNat = args := by
        rw [← taken, List.take_append_drop]
      have lengthEq : Int.ofNat (first :: more).length = n := by
        rw [← taken, List.length_take_of_le (Nat.le_of_not_gt enough)]
        exact Int.toNat_of_nonneg (by omega)
      rw [← splitAt]
      exact .keys (lengthEq.symm ▸ numberGrammar) (limits_iff.mp tail)

private theorem counted_complete {number key : Bytes} {keys : List Key} {tail limits}
    (num : Integer .numKeys number (Int.ofNat (key :: keys).length))
    (opts : Limits tail limits) :
    readCountedKeys number (key :: (keys ++ tail)) = .ok (key, keys, limits) := by
  change readCountedKeys number ((key :: keys) ++ tail) = _
  simp [readCountedKeys, (integer_iff ..).mpr num, limits_iff.mpr opts,
    bind, Except.bind, pure, Except.pure]

private theorem args_sound {name : Name} {args request}
    (h : Internal.decodeArgs name args = .ok request) : Arguments name args request := by
  unfold Internal.decodeArgs at h
  split at h
  all_goals
    first
    | obtain rfl := Except.ok.inj h
      constructor
    | obtain ⟨n, read, eq⟩ := bind_ok.mp h
      obtain rfl := pure_ok.mp eq
      first
      | exact .srandmemberCount ((integer_iff ..).mp read)
      | exact .spopCount ((integer_iff ..).mp read)
    | obtain ⟨⟨key, keys, limits⟩, read, eq⟩ := bind_ok.mp h
      obtain rfl := pure_ok.mp eq
      first
      | exact .sdiffcard (counted_sound read)
      | exact .sintercard (counted_sound read)
      | exact .sunioncard (counted_sound read)
    | cases h

private theorem args_complete {name : Name} {args request}
    (h : Arguments name args request) : Internal.decodeArgs name args = .ok request := by
  cases h with
  | sdiffcard h =>
    cases h with
    | keys num opts => simp [Internal.decodeArgs, counted_complete num opts, bind, Except.bind, pure, Except.pure]
  | sintercard h =>
    cases h with
    | keys num opts => simp [Internal.decodeArgs, counted_complete num opts, bind, Except.bind, pure, Except.pure]
  | sunioncard h =>
    cases h with
    | keys num opts => simp [Internal.decodeArgs, counted_complete num opts, bind, Except.bind, pure, Except.pure]
  | _ => simp_all [Internal.decodeArgs, ← integer_iff, bind, Except.bind, pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Data.Sets.Command) :
    decode argv = .ok request ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word args =>
      rw [decode]
      split
      · simp
      · rename_i found
        exact fun h => .command ((lookup_name_iff ..).mp found) (args_sound h)
  · rintro ⟨name, args⟩
    simp [decode, (lookup_name_iff ..).mpr name, args_complete args]

theorem driveFrame_executed_iff (store : Data.Store) (bytes rest : Bytes)
    (request : Data.Sets.Command) (reply : Data.Response) (next : Data.Store) :
    driveFrame store bytes (.ok (.executed request reply, rest)) next ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        Data.Sets.atomic store request reply next := by
  constructor
  · rintro ⟨choice, h⟩
    unfold driveFrameWith at h
    split at h
    · cases h
    · rename_i argv suffix read
      split at h
      · cases h
      · rename_i command decoded
        obtain ⟨⟨response, updated⟩, handled, observation⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using observation
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, (decode_iff ..).mp decoded, splitAt, choice, handled⟩
  · rintro ⟨wire, argv, frame, parsed, splitAt, choice, handled⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    exact ⟨choice, by simp [driveFrameWith, read, (decode_iff ..).mpr parsed, handled]⟩

theorem driveFrame_rejected_iff (store : Data.Store) (bytes rest : Bytes)
    (reason : Error) (next : Data.Store) :
    driveFrame store bytes (.ok (.rejected reason, rest)) next ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store := by
  constructor
  · rintro ⟨choice, h⟩
    unfold driveFrameWith at h
    split at h
    · cases h
    · rename_i argv suffix read
      split at h
      · rename_i error rejected
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using h
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, rejected, splitAt, rfl⟩
      · obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.map_eq_some_iff.mp h
        cases impossible
  · rintro ⟨wire, argv, frame, rejected, splitAt, rfl⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    exact ⟨[], by simp [driveFrameWith, read, rejected]⟩

theorem driveFrame_blocked_iff (store : Data.Store) (bytes retained : Bytes)
    (reason : Resp.FramingError) (next : Data.Store) :
    driveFrame store bytes (.error (reason, retained)) next ↔
      Wire.readFrame bytes = .error reason ∧ retained = bytes ∧ next = store := by
  constructor
  · rintro ⟨choice, h⟩
    unfold driveFrameWith at h
    split at h
    · rename_i error failure
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using h
      exact ⟨failure, rfl, rfl⟩
    · split at h
      · cases h
      · obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.map_eq_some_iff.mp h
        cases impossible
  · rintro ⟨failure, rfl, rfl⟩
    exact ⟨[], by simp [driveFrameWith, failure]⟩

end Silmaril.Proofs.Servers.Redis.SetArgv
