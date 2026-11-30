module

public import Silmaril.Servers.Redis.WireHistory.Foundation.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Foundation.Bridge
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Strings.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Foundation

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

/-- Unselected requests retain the inherited request or exact diagnostic. -/
theorem decode_inherited {argv : List Bytes} (h : FoundationArgv.decode argv = none) :
    decode argv = (Strings.decode argv).mapError Sum.inl := by
  cases base : Strings.decode argv <;> simp [decode, routeWith, h, base, Except.map, Except.mapError]

/-- SET with a modifier tail is always handled by the inherited String route. -/
theorem decode_set_options {word : Bytes} (token : foldName word = CommandName.set.token)
    (key value option : Bytes) (tail : List Bytes) :
    decode (word :: key :: value :: option :: tail) =
      (Strings.decode (word :: key :: value :: option :: tail)).mapError Sum.inl := by
  apply decode_inherited
  rw [FoundationArgv.decode, token]
  rfl

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : Strings.Parses argv request) : FoundationArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Foundation.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Foundation.decode_iff argv request

theorem decodeFrame_iff (bytes rest : Bytes) (request : Request) :
    decodeFrame bytes = .ok (.ok request, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Foundation.decodeFrame_iff bytes rest request

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits :=
  Strings.observedStep_eq limits

/-- A foundation dispatch uses the original deterministic step for its exact reply and store. -/
theorem foundation_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Command) (reply : Response) :
    observedStep limits store (ofFoundation request) reply next ↔
      Data.step limits store request = (reply, next) := by
  rw [observedStep_eq]
  rfl

theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  WireHistory.wireOutcomesWith_iff _ _ (observedStep_eq limits) initial clients reply outcome

end Silmaril.Servers.Redis.WireHistory.Foundation
