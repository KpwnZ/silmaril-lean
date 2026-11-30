module

public import Silmaril.Servers.Redis.WireHistory.SortedSets.Defs
import Silmaril.Servers.Redis.SortedSetArgv.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.SortedSets.Bridge
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.SortedSets

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : SortedSetArgv.decode argv = none) :
    decode argv = ((Bitmaps.Extended.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} {name : SortedSetArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((SortedSetArgv.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, SortedSetArgv.decode, (SortedSetArgv.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : Bitmaps.Extended.Request}
    (h : Bitmaps.Extended.Parses argv request) : SortedSetArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.SortedSets.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.SortedSets.decode_iff argv request

/-- Complete frames retain their exact suffix on both admission and argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.SortedSets.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  simp [observedStep, atomic, Bitmaps.Extended.observedStep_eq]

theorem inherited_step_iff (limits : Limits) (store next : Data.Store)
    (request : Bitmaps.Extended.Request) (reply : Response) :
    observedStep limits store (.inl request) reply next ↔
      Bitmaps.Extended.observedStep limits store request reply next := Iff.rfl

theorem sortedSet_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.SortedSets.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      Data.SortedSets.step store request = (reply, next) :=
  Proofs.Servers.Redis.WireHistory.SortedSets.sortedSet_step_iff limits store next request reply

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

end Silmaril.Servers.Redis.WireHistory.SortedSets
