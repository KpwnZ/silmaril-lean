module

public import Silmaril.Servers.Redis.ClockedArgv.Defs
import Silmaril.Servers.Redis.FoundationArgv.Thms
import Silmaril.Servers.Redis.SortedSetArgv.Thms
import Silmaril.Servers.Redis.SortedSetArgv.Scores.Thms
import Silmaril.Servers.Redis.SortedSetArgv.Count.Thms
import Silmaril.Servers.Redis.Syntax.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.ClockedArgv
open ListArgv (ascii)

private theorem liftFamily_iff {Req Err : Type} (inject : Req → Option Data.ClockedStore.Command)
    (tag : Err → Error) (decoded : Option (Except Err Req)) (request : Data.ClockedStore.Command) :
    liftFamily inject tag decoded = .ok request ↔
      ∃ data, decoded = some (.ok data) ∧ inject data = some request := by
  cases decoded with
  | none => simp [liftFamily]
  | some result =>
    cases result with
    | error reason => simp [liftFamily]
    | ok data => cases h : inject data <;> simp [liftFamily, h]

theorem decode_iff (limits : Data.Limits) (argv : List Bytes) (request : Data.ClockedStore.Command) :
    decode limits argv = .ok request ↔ Parses limits argv request := by
  constructor
  · intro accepted
    by_cases fits : Fits limits argv
    · refine ⟨fits, ?_⟩
      simp only [decode, ite_eq_left fits] at accepted
      cases selected : route argv with
      | expiry =>
        cases parsed : Lifetime.Expiry.parse argv with
        | error reason => simp [selected, parsed, Except.map, Except.mapError] at accepted
        | ok cmd =>
          simp [selected, parsed, Except.map, Except.mapError] at accepted
          exact accepted ▸ Grammar.expiry selected parsed
      | foundation =>
        rw [selected, liftFamily_iff] at accepted
        obtain ⟨_, parsed, injected⟩ := accepted
        exact .foundation selected ((FoundationArgv.decode_iff ..).mp parsed) injected
      | scores =>
        rw [selected, liftFamily_iff] at accepted
        obtain ⟨_, parsed, injected⟩ := accepted
        exact .scores selected ((SortedSetArgv.Scores.decode_iff ..).mp parsed) injected
      | count =>
        rw [selected, liftFamily_iff] at accepted
        obtain ⟨_, parsed, injected⟩ := accepted
        exact .count selected ((SortedSetArgv.Count.decode_iff ..).mp parsed) injected
      | removal =>
        rw [selected, liftFamily_iff] at accepted
        obtain ⟨_, parsed, injected⟩ := accepted
        exact .removal selected ((SortedSetArgv.decode_iff ..).mp parsed) injected
    · simp [decode, fits] at accepted
  · rintro ⟨fits, parsed⟩
    simp only [decode, ite_eq_left fits]
    cases parsed with
    | expiry selected accepted => simp [selected, accepted, Except.map, Except.mapError]
    | foundation selected parsed injected =>
      rw [selected, liftFamily_iff]
      exact ⟨_, (FoundationArgv.decode_iff ..).mpr parsed, injected⟩
    | scores selected parsed injected =>
      rw [selected, liftFamily_iff]
      exact ⟨_, (SortedSetArgv.Scores.decode_iff ..).mpr parsed, injected⟩
    | count selected parsed injected =>
      rw [selected, liftFamily_iff]
      exact ⟨_, (SortedSetArgv.Count.decode_iff ..).mpr parsed, injected⟩
    | removal selected parsed injected =>
      rw [selected, liftFamily_iff]
      exact ⟨_, (SortedSetArgv.decode_iff ..).mpr parsed, injected⟩

theorem core_parses {limits : Data.Limits} {argv : List Bytes}
    {request : Silmaril.Servers.Redis.Command} (fits : Fits limits argv)
    (parsed : Syntax.Parses argv request) :
    Parses limits argv (Data.ClockedStore.Command.ofCore request) := by
  have core := (Syntax.parse_iff ..).mpr parsed
  obtain ⟨word, token, rfl⟩ := parsed
  refine ⟨fits, @Grammar.expiry _ (.core request) ?_ ?_⟩
  · simp only [route, token]
    cases request <;> rfl
  · have inherited : Lifetime.parse (word :: Syntax.arguments request) = .ok (.core request) := by
      simp only [Lifetime.parse, token]
      cases request <;>
        change (Lifetime.Command.core <$> (Syntax.parse _).mapError _) = _ <;>
        rw [core] <;> rfl
    simp [Lifetime.Expiry.parse, inherited, Lifetime.Expiry.Command.ofLifetime]

theorem setter_parses {limits : Data.Limits} {setter : Lifetime.Expiry.Setter}
    {word key argument : Bytes} {options : List Bytes}
    (token : foldName word = setter.token) (fits : Fits limits (word :: key :: argument :: options)) :
    Parses limits (word :: key :: argument :: options) (.at key (.setExpiry setter argument options)) := by
  refine ⟨fits, @Grammar.expiry _ (.setExpiry setter key argument options) ?_ ?_⟩
  · simp only [route, token]
    cases setter <;> decide
  · cases setter <;> cases options <;>
      (simp only [Lifetime.Expiry.parse, Lifetime.parse, Syntax.parse, token]; rfl)

theorem query_parses {limits : Data.Limits} {query : Lifetime.Expiry.Query} {word key : Bytes}
    (token : foldName word = query.token) (fits : Fits limits [word, key]) :
    Parses limits [word, key] (.at key (.query query)) := by
  refine ⟨fits, @Grammar.expiry _ (.query query key) ?_ ?_⟩
  · simp only [route, token]
    cases query <;> decide
  · cases query <;> (simp only [Lifetime.Expiry.parse, Lifetime.parse, Syntax.parse, token]; rfl)

theorem persist_parses {limits : Data.Limits} {word key : Bytes}
    (token : foldName word = ascii "PERSIST") (fits : Fits limits [word, key]) :
    Parses limits [word, key] (.at key .persist) := by
  refine ⟨fits, @Grammar.expiry _ (.persist key) ?_ ?_⟩
  · simp only [route, token]
    decide
  · simp only [Lifetime.Expiry.parse, Lifetime.parse, token]
    rfl

end Silmaril.Proofs.Servers.Redis.ClockedArgv

end
