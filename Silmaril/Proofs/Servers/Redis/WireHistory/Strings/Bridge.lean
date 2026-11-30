module

public import Silmaril.Servers.Redis.WireHistory.Strings.Defs
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.StringArgv.Thms
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Strings

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Strings
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

theorem names_disjoint (name : StringArgv.Name) : WireHistory.dispatch? name.token = none := by
  cases name <;> decide

theorem decode_string {word : Bytes} {name : StringArgv.Name} (token : foldName word = name.token)
    (args : List Bytes) : decode (word :: args) =
      ((StringArgv.decode (word :: args)).map Sum.inr).mapError Error.string := by
  simp [decode, WireHistory.decode, token, names_disjoint]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  constructor
  · intro decoded
    cases inherited : WireHistory.decode argv with
    | ok command =>
      simp [decode, inherited, Except.map, Except.mapError] at decoded
      subst request
      exact .legacy ((WireHistory.decode_iff ..).mp inherited)
    | error reason =>
      cases reason <;> simp [decode, inherited, Except.map, Except.mapError] at decoded
      case unsupportedCommand =>
        cases string : StringArgv.decode argv <;> simp [string] at decoded
        subst request
        exact .string ((StringArgv.decode_iff ..).mp string)
  · intro parsed
    cases parsed with
    | legacy parsed => simp [decode, (WireHistory.decode_iff ..).mpr parsed, Except.map, Except.mapError]
    | string parsed =>
      cases parsed with
      | command token args =>
        rw [decode_string token, (StringArgv.decode_iff ..).mpr (.command token args)]
        rfl

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  rw [observedStep, WireHistory.Strings.atomic, WireHistory.observedStep_eq, Data.Strings.atomic]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store)
    (clients : List WireHistory.ClientLog) (reply : Nat → Response)
    (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits) initial history outcome := by
  obtain ⟨log, final⟩ := outcome
  simp only [wireReplay, observedStep_eq]
  constructor
  · rintro ⟨_, history, clean, replayed⟩
    exact ⟨history, clean, Data.AdmissibleHistory.replay_sound replayed⟩
  · rintro ⟨history, clean, allowed⟩
    obtain ⟨choices, replayed⟩ := Data.AdmissibleHistory.replay_complete allowed
    exact ⟨choices, history, clean, replayed⟩

end Silmaril.Proofs.Servers.Redis.WireHistory.Strings
