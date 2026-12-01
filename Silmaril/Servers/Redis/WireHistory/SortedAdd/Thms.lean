module

public import Silmaril.Servers.Redis.WireHistory.SortedAdd.Defs
import Silmaril.Servers.Redis.WireHistory.SortedCount.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.SortedAdd.Bridge
import Silmaril.Servers.Redis.SortedSetArgv.Add.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.SortedAdd

open Data.Lcs (Config)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : SortedSetArgv.Add.decode argv = none) :
    decode argv = (SortedCount.decode argv).mapError Sum.inl := by
  cases old : SortedCount.decode argv <;> simp [decode, routeWith, h, old, Except.map, Except.mapError]

theorem decode_selected {word : Bytes} (token : foldName word = SortedSetArgv.Add.token) (args : List Bytes) :
    decode (word :: args) = ((SortedSetArgv.Add.decodeArgs args).map ofSortedSet).mapError Sum.inr := by
  simp [decode, routeWith, SortedSetArgv.Add.decode, token]

theorem inherited_unselected {argv : List Bytes} {request : Request} (h : SortedCount.Parses argv request) :
    SortedSetArgv.Add.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.SortedAdd.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.SortedAdd.decode_iff argv request

/-- Complete frames preserve the exact suffix on both success and argv rejection. -/
theorem decodeFrame_iff (config : Config) (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame config bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt config.val.maxBulkLen frame argv ∧
        bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.SortedAdd.decodeFrame_iff config bytes rest result

theorem decodeLog_iff (config : Config) (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) :
    decodeLog config client bytes slots = some calls ↔ Decodes config client bytes slots calls :=
  WireHistory.decodeLogWithAt_iff decode_iff client bytes slots calls

theorem response_injective : Function.Injective response :=
  SortedCount.response_injective

/-- Preserve the typed ZADD reply and full next store, including when the
handler rejects conflicting flags. -/
theorem zadd_step_iff (config : Config) (sparseMaxBytes : Nat) (store next : Data.Store)
    (key : Key) (options : Data.SortedSets.AddOptions) (first : UInt64 × Bytes)
    (more : List (UInt64 × Bytes)) (result : Response) :
    observedStep config sparseMaxBytes store (ofSortedSet (.zadd key options first more)) result next ↔
      let (typed, after) := Data.SortedSets.step store (.zadd key options first more)
      result = response typed ∧ next = after :=
  Proofs.Servers.Redis.WireHistory.SortedAdd.zadd_step_iff config sparseMaxBytes store next key options first more result

theorem wireReplay_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store)
    (clients : List ClientLog) (result : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete config clients result = some history) :
    wireReplay config sparseMaxBytes initial clients result choices outcome ↔
      Data.AdmissibleHistory.replay (atomic config sparseMaxBytes) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWithAt, clean, Lcs.observedStep_eq]

theorem replay_occurrences {config : Config} {sparseMaxBytes : Nat} {initial final : Data.Store}
    {clients : List ClientLog} {result : Nat → Response} {choices : List Nat}
    {log : List (State.Op Request Response)}
    (ran : wireReplay config sparseMaxBytes initial clients result choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  WireHistory.replayWith_occurrencesAt ran

theorem wireOutcomes_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store)
    (clients : List ClientLog) (result : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay config sparseMaxBytes initial clients result choices outcome) ↔
      ∃ history, complete config clients result = some history ∧
        Data.AdmissibleHistory.admissible (atomic config sparseMaxBytes) initial history outcome :=
  WireHistory.wireOutcomesWithAt_iff _ _ (Lcs.observedStep_eq config sparseMaxBytes) initial clients result outcome

end Silmaril.Servers.Redis.WireHistory.SortedAdd
