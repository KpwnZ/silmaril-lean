module

public import Silmaril.Servers.Redis.StreamArgv.Defs
import Silmaril.Servers.Redis.StringArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv
open Data.Stream (ID)

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun n : Name => word == n.token) h)
  · intro h
    rw [h]
    cases name <;> rfl

theorem component_iff (word : Bytes) (value : UInt64) :
    component? word = some value ↔ Grammar.Component word value := by
  constructor
  · intro h
    unfold component? at h
    split at h
    · rename_i valid
      dsimp only at h
      split at h
      · rename_i fits
        cases h
        exact ⟨_, ⟨valid.2.1, valid.2.2.1, List.all_eq_true.mp valid.2.2.2, rfl⟩,
          valid.1, fits, rfl⟩
      · cases h
    · cases h
  · rintro ⟨_, ⟨nonempty, zeros, digits, rfl⟩, length, fits, rfl⟩
    rw [component?, ite_eq_left ⟨length, nonempty, zeros, List.all_eq_true.mpr digits⟩, ite_eq_left fits]

theorem id_iff (word : Bytes) (id : ID) : id? word = some id ↔
    word.length ≤ 41 ∧ ∃ ms seq, word.splitOn 0x2d = [ms, seq] ∧
      Grammar.Component ms id.ms ∧ Grammar.Component seq id.seq := by
  by_cases length : word.length ≤ 41
  · have bounded : (word.drop 41).isEmpty :=
      List.isEmpty_iff.mpr (List.drop_eq_nil_iff.mpr length)
    rw [id?, ite_eq_left bounded, and_iff_right length]
    constructor
    · intro h
      split at h
      · rename_i ms seq parts
        cases hm : component? ms <;> cases hs : component? seq <;>
          simp [hm, hs, bind, Option.bind, pure] at h
        subst id
        exact ⟨ms, seq, parts, (component_iff ..).mp hm, (component_iff ..).mp hs⟩
      · cases h
    · rintro ⟨ms, seq, parts, hm, hs⟩
      cases id
      simp [parts, (component_iff ..).mpr hm, (component_iff ..).mpr hs, bind, Option.bind, pure]
  · have unbounded : ¬ (word.drop 41).isEmpty :=
      fun h => length (List.drop_eq_nil_iff.mp (List.isEmpty_iff.mp h))
    simp [id?, unbounded, length]

private theorem readRange_sound {key lo hi : Bytes} {opts : List Bytes} {rev : Bool} {request : Data.Stream.Command}
    (h : readRange key lo hi opts rev = .ok request) :
    ∃ start stop count, bound? lo = some start ∧ bound? hi = some stop ∧ readCount opts = .ok count ∧
      request = (if rev then .xrevrange key stop start count else .xrange key start stop count) := by
  cases loRead : bound? lo <;> cases hiRead : bound? hi <;> cases countRead : readCount opts <;>
    simp [readRange, loRead, hiRead, countRead, require, Option.elim, bind, Except.bind, pure,
      Except.pure] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩

private theorem decodeArgs_sound {name : Name} {args : List Bytes} {request : Data.Stream.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · rename_i key word field value rest
    cases pairs : StringArgv.Internal.readPairs rest [] <;> cases idRead : id? word <;>
      simp [pairs, idRead, require, Option.elim, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i within
      cases h
      exact .xadd idRead (StringArgv.pairs_iff.mp pairs) (Nat.le_of_not_gt within)
  · cases h; exact .xlen
  · rename_i key word rest
    cases idRead : id? word <;> cases ids : rest.mapM id? <;>
      simp [idRead, ids, require, Option.elim, bind, Except.bind, pure, Except.pure] at h
    cases h
    exact .xdel idRead ids
  · obtain ⟨_, _, _, lo, hi, count, rfl⟩ := readRange_sound h
    exact .xrange lo hi count
  · obtain ⟨_, _, _, lo, hi, count, rfl⟩ := readRange_sound h
    exact .xrevrange lo hi count
  · cases h

private theorem decodeArgs_complete {name : Name} {args : List Bytes} {request : Data.Stream.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | xadd idRead pairs within =>
    simp [decodeArgs, idRead, StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind]
  | _ => simp [decodeArgs, readRange, *, require, Option.elim, bind, Except.bind, pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Data.Stream.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases selected : name? (foldName word) with
      | none => simp [decode, selected]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp selected)
          (decodeArgs_sound (by simpa [decode, selected] using h))
  · rintro ⟨token, parsed⟩
    simp [decode, (name_iff ..).mpr token, decodeArgs_complete parsed]

end Silmaril.Proofs.Servers.Redis.StreamArgv
