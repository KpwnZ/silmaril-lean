module

public import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.PackedBitfields.Bridge
import Silmaril.Servers.Redis.PackedBitfieldArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Arrays.Thms
import Silmaril.Servers.Redis.Data.ResponseAdapter.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.PackedBitfields

open Data (Limits)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : PackedBitfieldArgv.decode argv = none) :
    decode argv = ((Arrays.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} {name : PackedBitfieldArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((PackedBitfieldArgv.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, PackedBitfieldArgv.decode, (PackedBitfieldArgv.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : Arrays.Request}
    (h : Arrays.Parses argv request) : PackedBitfieldArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.PackedBitfields.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.PackedBitfields.decode_iff argv request

/-- A complete frame retains its suffix on admission and on argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.PackedBitfields.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  simp [observedStep, atomic, Arrays.observedStep_eq]

theorem inherited_step_iff (limits : Limits) (store next : Data.Store)
    (request : Arrays.Request) (reply : Arrays.Response) :
    observedStep limits store (.inl request) (reply.mapError HandlerError.inherited) next ↔
      Arrays.observedStep limits store request reply next :=
  Data.ResponseAdapter.atomic_iff (by intro a b h; exact HandlerError.inherited.inj h) _ _ _ _ _

theorem packedError_injective : Function.Injective packedError := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- The adapted response contains the entire original reply and typed next store. -/
theorem packed_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.PackedBitfields.Command) (reply : Data.PackedBitfields.Response) :
    observedStep limits store (.inr request) (reply.mapError packedError) next ↔
      Data.PackedBitfields.step limits store request = (reply, next) :=
  Data.ResponseAdapter.atomic_iff packedError_injective _ _ _ _ _

/-- Characterize every observed packed result, including command-level errors. -/
theorem packed_response_iff (limits : Limits) (store next : Data.Store)
    (request : Data.PackedBitfields.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      ((Data.PackedBitfields.step limits store request).1.mapError packedError,
        (Data.PackedBitfields.step limits store request).2) = (reply, next) :=
  Proofs.Servers.Redis.WireHistory.PackedBitfields.packed_response_iff limits store next request reply

/-- An admitted frame and its observation give the same request, full reply and
next store as the framed grammar followed by the composed typed handler. -/
theorem frame_step_iff (limits : Limits) (store next : Data.Store) (bytes rest : Bytes)
    (request : Request) (reply : Response) :
    (decodeFrame bytes = .ok (.ok request, rest) ∧ observedStep limits store request reply next) ↔
      (∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ Parses argv request) ∧
        atomic limits store request reply next := by
  simp [decodeFrame_iff, decode_iff, observedStep_eq]

theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, observedStep_eq]

theorem replay_occurrences {limits : Limits} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → Response} {choices : List Nat} {log : List (State.Op Request Response)}
    (ran : wireReplay limits initial clients reply choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  WireHistory.replayWith_occurrences ran

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  WireHistory.wireOutcomesWith_iff _ _ (observedStep_eq limits) initial clients reply outcome

end Silmaril.Servers.Redis.WireHistory.PackedBitfields
