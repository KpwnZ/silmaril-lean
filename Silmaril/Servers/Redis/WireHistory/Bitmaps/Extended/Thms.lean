module

public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Bitmaps.Extended.Bridge
import Silmaril.Servers.Redis.BitmapArgv.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Thms
import Silmaril.Servers.Redis.WireHistory.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : BitmapArgv.Extended.decode argv = none) :
    decode argv = (Bitmaps.decode argv).mapError Sum.inl := by
  cases old : Bitmaps.decode argv <;> simp [decode, routeWith, h, old, Except.map]

theorem decode_selected {word : Bytes} {name : BitmapArgv.Extended.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((BitmapArgv.Extended.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, BitmapArgv.Extended.decode, (BitmapArgv.Extended.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : Bitmaps.Parses argv request) : BitmapArgv.Extended.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Bitmaps.Extended.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Bitmaps.Extended.decode_iff argv request

theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.Bitmaps.Extended.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits :=
  Bitmaps.observedStep_eq limits

theorem bitmap_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Bitmaps.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      Data.Bitmaps.step limits store request = (reply, next) :=
  Bitmaps.bitmap_step_iff limits store next request reply

theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, Bitmaps.observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  WireHistory.wireOutcomesWith_iff _ _ (observedStep_eq limits) initial clients reply outcome

end Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended
