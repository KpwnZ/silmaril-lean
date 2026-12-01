module

public import Silmaril.Servers.Redis.SortedSetArgv.Count.Defs
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count.Exact
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SortedSetArgv.Count
open Data.SortedSets (Score ScoreBound)
open ListArgv (ascii)

theorem score_iff (word : Bytes) (score : Score) :
    score? word = some score ↔ Grammar.Value word score := by
  constructor
  · intro parsed
    unfold score? at parsed
    split at parsed
    · rename_i spelling
      subst word
      cases parsed
      exact .negativeInfinity
    split at parsed
    · rename_i spelling
      subst word
      cases parsed
      exact .positiveInfinity
    cases read : ListArgv.signed? word with
    | none => simp [read] at parsed
    | some n =>
      by_cases range : InExactRange n
      · exact .integer ((ListArgv.signed_iff ..).mp read) range
          ((integerScore_iff n range score).mp (by simpa [read, range] using parsed))
      · simp [read, range] at parsed
  · intro grammar
    cases grammar with
    | negativeInfinity => rfl
    | positiveInfinity => rfl
    | integer spelling range bits =>
      have read := (ListArgv.signed_iff ..).mpr spelling
      have neg : word ≠ ascii "-inf" := by rintro rfl; cases read
      have pos : word ≠ ascii "+inf" := by rintro rfl; cases read
      simpa [score?, neg, pos, read, range] using (integerScore_iff _ range score).mpr bits

theorem bound_iff (word : Bytes) (bound : ScoreBound) :
    bound? word = some bound ↔ Grammar.Bound word bound := by
  constructor
  · intro parsed
    unfold bound? at parsed
    split at parsed
    · obtain ⟨score, read, rfl⟩ := Option.map_eq_some_iff.mp parsed
      exact .open_ ((score_iff ..).mp read)
    · rename_i excluded
      obtain ⟨score, read, rfl⟩ := Option.map_eq_some_iff.mp parsed
      refine .closed ?_ ((score_iff ..).mp read)
      cases word with
      | nil => simp
      | cons byte body =>
        intro head
        simp only [List.head?_cons, Option.some.injEq] at head
        subst byte
        exact excluded body rfl
  · intro grammar
    cases grammar with
    | closed head value =>
      unfold bound?
      split
      · simp at head
      · simp [(score_iff ..).mpr value]
    | open_ value => simp [bound?, (score_iff ..).mpr value]

private theorem decodeArgs_sound {args : List Bytes} {request : Data.SortedSets.Command}
    (parsed : decodeArgs args = .ok request) :
    ∃ key min max lower upper, args = [key, min, max] ∧ request = .zcount key lower upper ∧
      Grammar.Bound min lower ∧ Grammar.Bound max upper := by
  unfold decodeArgs at parsed
  split at parsed
  · rename_i key min max
    cases hmin : bound? min <;> cases hmax : bound? max <;> simp [hmin, hmax, Option.elim, Bind.bind, Except.bind, Pure.pure, Except.pure] at parsed
    subst request
    exact ⟨_, _, _, _, _, rfl, rfl, (bound_iff ..).mp hmin, (bound_iff ..).mp hmax⟩
  · contradiction

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      by_cases tokenMatch : foldName word = token
      · intro h
        obtain ⟨key, min, max, lower, upper, rfl, rfl, hmin, hmax⟩ :=
          decodeArgs_sound (by simpa [decode, tokenMatch] using h)
        exact .zcount tokenMatch hmin hmax
      · simp [decode, tokenMatch]
  · rintro ⟨tokenMatch, hmin, hmax⟩
    simp [decode, tokenMatch, decodeArgs, (bound_iff ..).mpr hmin, (bound_iff ..).mpr hmax,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

end Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count
