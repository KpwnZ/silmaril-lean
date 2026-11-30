module

public import Silmaril.Servers.Redis.WireHistory.Strings.Defs
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.Strings.Bridge

public section

namespace Silmaril.Servers.Redis.WireHistory.Strings

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

/-- Each string command name is outside the original router's dispatch domain. -/
theorem names_disjoint (name : StringArgv.Name) : WireHistory.dispatch? name.token = none :=
  Proofs.Servers.Redis.WireHistory.Strings.names_disjoint name

/-- The selected string reader supplies the request or the exact rejection reason. -/
theorem decode_string {word : Bytes} {name : StringArgv.Name} (token : foldName word = name.token)
    (args : List Bytes) : decode (word :: args) =
      ((StringArgv.decode (word :: args)).map Sum.inr).mapError Error.string :=
  Proofs.Servers.Redis.WireHistory.Strings.decode_string token args

/-- Inherited successful requests retain the original decoded command. -/
theorem decode_legacy {argv : List Bytes} {request : WireHistory.Request}
    (decoded : WireHistory.decode argv = .ok request) : decode argv = .ok (.inl request) := by
  simp [decode, decoded, Except.map, Except.mapError]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Strings.decode_iff argv request

/-- One admitted frame per slot, with the original client ID and slot metadata. -/
theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List WireHistory.Slot)
    (calls : History Request) : decodeLog client bytes slots = some calls ↔
      Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

/-- Router and typed dispatch agree for every initial store, concrete reply and next store. -/
theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits :=
  Proofs.Servers.Redis.WireHistory.Strings.observedStep_eq limits

/-- For each schedule trace, the identified log, concrete replies and entire final
store are exactly those of typed replay. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List WireHistory.ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, clean, observedStep_eq]

/-- Over all scheduler choices, the allowed identified logs and final stores are
exactly the admissible typed outcomes of the decoded history. -/
theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store)
    (clients : List WireHistory.ClientLog) (reply : Nat → Response)
    (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  Proofs.Servers.Redis.WireHistory.Strings.wireOutcomes_iff limits initial clients reply outcome

end Silmaril.Servers.Redis.WireHistory.Strings
