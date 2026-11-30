module

public import Silmaril.Servers.Redis.WireHistory.Streams.Defs
import all Silmaril.Servers.Redis.Data.Stream.Defs
import Silmaril.Servers.Redis.StreamArgv.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.Streams.Bridge
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.SortedSets.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Streams

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : StreamArgv.decode argv = none) :
    decode argv = ((SortedSets.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} {name : StreamArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((StreamArgv.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, StreamArgv.decode, (StreamArgv.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : SortedSets.Request}
    (h : SortedSets.Parses argv request) : StreamArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Streams.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Streams.decode_iff argv request

/-- Complete frames retain their exact suffix on both admission and argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.Streams.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  simp [observedStep, atomic, SortedSets.observedStep_eq]

theorem inherited_step_iff (limits : Limits) (store next : Data.Store)
    (request : SortedSets.Request) (reply : Response) :
    observedStep limits store (.inl request) reply next ↔
      SortedSets.observedStep limits store request reply next := Iff.rfl

theorem stream_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Stream.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      Data.Stream.step store request = (reply, next) := Iff.rfl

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

end Silmaril.Servers.Redis.WireHistory.Streams
