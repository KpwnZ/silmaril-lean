module

public import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.HyperLogLog.Bridge
import Silmaril.Servers.Redis.HllArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Thms
import Silmaril.Servers.Redis.Data.ResponseAdapter.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.HyperLogLog

open Data (Limits)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : HllArgv.decode argv = none) :
    decode argv = ((PackedBitfields.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} (name : foldName word = HllArgv.token) (args : List Bytes) :
    decode (word :: args) = ((HllArgv.decodeArgs args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, HllArgv.decode, name]

theorem decode_keyless {word : Bytes} (name : foldName word = HllArgv.token) :
    decode [word] = .error (.inr .wrongArity) :=
  decode_selected name []

theorem inherited_unselected {argv : List Bytes} {request : PackedBitfields.Request}
    (h : PackedBitfields.Parses argv request) : HllArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.HyperLogLog.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.HyperLogLog.decode_iff argv request

/-- A complete frame retains its suffix on admission and on argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.HyperLogLog.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) (sparseMaxBytes : Nat) :
    observedStep limits sparseMaxBytes = atomic limits sparseMaxBytes :=
  Proofs.Servers.Redis.WireHistory.HyperLogLog.observedStep_eq limits sparseMaxBytes

theorem inherited_step_iff (limits : Limits) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : PackedBitfields.Request) (reply : Response) :
    observedStep limits sparseMaxBytes store (.inl request) reply next ↔
      PackedBitfields.observedStep limits store request reply next :=
  Iff.rfl

/-- The entire reply and next store of the partial PFADD transition. -/
theorem pfadd_response_iff (limits : Limits) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : Data.HyperLogLog.Command) (reply : Response) :
    observedStep limits sparseMaxBytes store (.inr request) reply next ↔
      pfaddStep limits sparseMaxBytes store request = some (reply, next) :=
  Iff.rfl

theorem pfaddError_injective : Function.Injective pfaddError := by
  intro a b h
  exact Arrays.HandlerError.inherited.inj (PackedBitfields.HandlerError.inherited.inj h)

theorem pfadd_step_iff (limits : Limits) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : Data.HyperLogLog.Command) (reply : Data.Response) :
    observedStep limits sparseMaxBytes store (.inr request) (reply.mapError pfaddError) next ↔
      Data.HyperLogLog.step limits sparseMaxBytes store (.inr request) = some (reply, next) := by
  rw [observedStep_eq]
  exact Data.ResponseAdapter.atomic_iff pfaddError_injective _ _ _ _ _

/-- An admitted PFADD with no underlying transition cannot supply any legal slot. -/
theorem pfadd_no_step {limits : Limits} {sparseMaxBytes : Nat} {store next : Data.Store}
    {request : Data.HyperLogLog.Command} {reply : Response}
    (guard : Data.HyperLogLog.step limits sparseMaxBytes store (.inr request) = none) :
    ¬ observedStep limits sparseMaxBytes store (.inr request) reply next := by
  simp [pfadd_response_iff, pfaddStep, guard]

/-- An admitted frame and its observation give the same request, full reply and
next store as the framed grammar followed by the composed typed handler. -/
theorem frame_step_iff (limits : Limits) (sparseMaxBytes : Nat) (store next : Data.Store)
    (bytes rest : Bytes) (request : Request) (reply : Response) :
    (decodeFrame bytes = .ok (.ok request, rest) ∧ observedStep limits sparseMaxBytes store request reply next) ↔
      (∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ Parses argv request) ∧
        atomic limits sparseMaxBytes store request reply next := by
  simp [decodeFrame_iff, decode_iff, observedStep_eq]

theorem wireReplay_iff (limits : Limits) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits sparseMaxBytes initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits sparseMaxBytes) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, observedStep_eq]

theorem replay_occurrences {limits : Limits} {sparseMaxBytes : Nat} {initial final : Data.Store}
    {clients : List ClientLog} {reply : Nat → Response} {choices : List Nat} {log : List (State.Op Request Response)}
    (ran : wireReplay limits sparseMaxBytes initial clients reply choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  WireHistory.replayWith_occurrences ran

theorem wireOutcomes_iff (limits : Limits) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits sparseMaxBytes initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits sparseMaxBytes) initial history outcome :=
  WireHistory.wireOutcomesWith_iff _ _ (observedStep_eq limits sparseMaxBytes) initial clients reply outcome

end Silmaril.Servers.Redis.WireHistory.HyperLogLog
