module

public import Silmaril.Servers.Redis.WireHistory.Arrays.Defs
import Silmaril.Servers.Redis.ArrayArgv.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.Arrays.Bridge
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Streams.Thms
import Silmaril.Servers.Redis.Data.ResponseAdapter.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Arrays

open Data (Limits)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : ArrayArgv.decode argv = none) :
    decode argv = ((Streams.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} {name : ArrayArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((ArrayArgv.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, ArrayArgv.decode, (ArrayArgv.name_iff ..).mpr token]

theorem inherited_unselected {argv : List Bytes} {request : Streams.Request}
    (h : Streams.Parses argv request) : ArrayArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Arrays.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Arrays.decode_iff argv request

/-- Complete frames retain their exact suffix on both admission and argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.Arrays.decodeFrame_iff bytes rest result

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  simp [observedStep, atomic, Streams.observedStep_eq]

/-- A prior router response retains its entire payload and final store. -/
theorem inherited_step_iff (limits : Limits) (store next : Data.Store)
    (request : Streams.Request) (reply : Data.Response) :
    observedStep limits store (.inl request) (reply.mapError HandlerError.inherited) next ↔
      Streams.observedStep limits store request reply next :=
  Data.ResponseAdapter.atomic_iff (by intro a b h; exact HandlerError.inherited.inj h) _ _ _ _ _

/-- A hash observation retains the entire chosen reply, including sampling order
and field/value pairs, and the complete typed next store. -/
theorem hash_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Hash.Command) (reply : Response) :
    observedStep limits store (ofHash (.inl request)) reply next ↔
      ∃ original, Data.Hash.atomic store request original next ∧
        original.mapError HandlerError.inherited = reply := by
  rw [observedStep_eq]
  rfl

/-- Counted hash calls keep their exact response and full typed next store. -/
theorem counted_hash_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Hash.Counted.Command) (reply : Response) :
    observedStep limits store (ofHash (.inr request)) reply next ↔
      ((Data.Hash.Counted.step store request).1.mapError HandlerError.inherited,
        (Data.Hash.Counted.step store request).2) = (reply, next) := by
  rw [observedStep_eq]
  change (∃ original, Data.Hash.Counted.step store request = (original, next) ∧
    original.mapError HandlerError.inherited = reply) ↔ _
  rcases h : Data.Hash.Counted.step store request with ⟨original, updated⟩
  simp [and_comm]

theorem arrayError_injective : Function.Injective arrayError := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Exact array response and full store as returned by the typed handler. -/
theorem array_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Arrays.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      ((Data.Arrays.step store request).1.mapError arrayError, (Data.Arrays.step store request).2) =
        (reply, next) :=
  Proofs.Servers.Redis.WireHistory.Arrays.array_step_iff limits store next request reply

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

end Silmaril.Servers.Redis.WireHistory.Arrays
