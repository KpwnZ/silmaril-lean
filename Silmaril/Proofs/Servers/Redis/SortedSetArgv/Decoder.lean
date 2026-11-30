module

public import Silmaril.Servers.Redis.SortedSetArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SortedSetArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SortedSetArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun n : Name => word == n.token) h)
  · intro h
    rw [h]
    cases name <;> rfl

private theorem decodeRange_iff (key start stop : Bytes) (options : List Bytes) (request : Data.SortedSets.Command) :
    decodeRange key start stop options = .ok request ↔
      ∃ first last rev, ListArgv.Grammar.Signed start first ∧ ListArgv.Grammar.Signed stop last ∧
        Grammar.Reverse options rev ∧ request = .zrange key (.rank first last) rev false := by
  constructor
  · intro h
    unfold decodeRange at h
    cases options with
    | nil =>
      simp only [bind, Except.bind] at h
      split at h
      · rename_i first last firstRead lastRead
        cases h
        exact ⟨first, last, false, (ListArgv.signed_iff ..).mp firstRead,
          (ListArgv.signed_iff ..).mp lastRead, .forward, rfl⟩
      · contradiction
    | cons word tail =>
      cases tail with
      | nil =>
        by_cases keyword : ListArgv.Keyword word "REV"
        · simp only [ite_eq_left keyword, bind, Except.bind] at h
          split at h
          · rename_i first last firstRead lastRead
            cases h
            exact ⟨first, last, true, (ListArgv.signed_iff ..).mp firstRead,
              (ListArgv.signed_iff ..).mp lastRead, .reverse keyword, rfl⟩
          · contradiction
        · simp [keyword, bind, Except.bind] at h
      | cons next rest => contradiction
  · rintro ⟨first, last, rev, firstRead, lastRead, direction, rfl⟩
    have startRead := (ListArgv.signed_iff ..).mpr firstRead
    have stopRead := (ListArgv.signed_iff ..).mpr lastRead
    cases direction <;> simp [decodeRange, *, bind, Except.bind, pure, Except.pure]

private theorem decodeArgs_sound {name : Name} {args : List Bytes} {request : Data.SortedSets.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · cases h; exact .zcard
  · cases h; exact .zrem
  · cases h; exact .zrank
  · cases h; exact .zrevrank
  · obtain ⟨_, _, _, first, last, direction, rfl⟩ := (decodeRange_iff ..).mp h
    exact .zrange first last direction
  · contradiction

private theorem decodeArgs_complete {name : Name} {args : List Bytes} {request : Data.SortedSets.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | zrange first last direction => exact (decodeRange_iff ..).mpr ⟨_, _, _, first, last, direction, rfl⟩
  | _ => rfl

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases selected : name? (foldName word) with
      | none => simp [decode, selected]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp selected) (decodeArgs_sound (by simpa [decode, selected] using h))
  · rintro ⟨token, parsed⟩
    simp [decode, (name_iff ..).mpr token, decodeArgs_complete parsed]

end Silmaril.Proofs.Servers.Redis.SortedSetArgv
