module

public import Silmaril.Servers.Redis.WireHistory.Keyspace.Defs
import Silmaril.Servers.Redis.KeyspaceArgv.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.Keyspace.Bridge
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Foundation.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Keyspace

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : KeyspaceArgv.decode argv = none) :
    decode argv = ((Foundation.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} {name : KeyspaceArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((KeyspaceArgv.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, KeyspaceArgv.decode, (KeyspaceArgv.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : Foundation.Request}
    (h : Foundation.Parses argv request) : KeyspaceArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Keyspace.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Keyspace.decode_iff argv request

/-- Complete frames retain their exact suffix on both admission and argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.Keyspace.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  simp [observedStep, atomic, Foundation.observedStep_eq]

theorem keyspace_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Keyspace.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      Data.Keyspace.step store request = (reply, next) := Iff.rfl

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

end Silmaril.Servers.Redis.WireHistory.Keyspace
