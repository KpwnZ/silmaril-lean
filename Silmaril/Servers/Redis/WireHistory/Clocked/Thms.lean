module

public import Silmaril.Servers.Redis.WireHistory.Clocked.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Clocked.Replay
import Silmaril.Servers.Redis.ClockedArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Thms

public section

namespace Silmaril.Servers.Redis.WireHistory.Clocked

open Data (Limits)
open Data.ClockedStore (Database)

/-- Both an admitted argv and a rejected argv consume exactly their one frame. -/
theorem decodeFrame_iff (limits : Limits) (bytes rest : Bytes)
    (result : Except ClockedArgv.Error Data.ClockedStore.Command) :
    decodeFrame limits bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt limits.maxBulkLen frame argv ∧
        bytes = frame ++ rest ∧ ClockedArgv.decode limits argv = result :=
  Proofs.Servers.Redis.WireHistory.Clocked.decodeFrame_iff limits bytes rest result

theorem decodeFrame_parses_iff (limits : Limits) (bytes rest : Bytes)
    (command : Data.ClockedStore.Command) :
    decodeFrame limits bytes = .ok (.ok command, rest) ↔
      ∃ frame argv, Wire.FrameAt limits.maxBulkLen frame argv ∧
        bytes = frame ++ rest ∧ ClockedArgv.Parses limits argv command := by
  simp only [decodeFrame_iff, ClockedArgv.decode_iff]

theorem decodeLog_iff (limits : Limits) (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Data.ClockedStore.Command) :
    decodeLog limits client bytes slots = some calls ↔ Decodes limits client bytes slots calls :=
  decodeLogWithAt_iff (ClockedArgv.decode_iff limits) client bytes slots calls

theorem runStep_iff (limits : Limits) (db next : Database) (event : Input)
    (reply : Option Data.ClockedStore.Response) :
    runStep limits db event = some (reply, next) ↔ Atomic limits db event reply next :=
  Proofs.Servers.Redis.WireHistory.Clocked.runStep_iff limits db next event reply

theorem atomic_mono {limits : Limits} {db next : Database} {event : Input}
    {reply : Option Data.ClockedStore.Response} (h : Atomic limits db event reply next) :
    db.now.val ≤ next.now.val :=
  Proofs.Servers.Redis.WireHistory.Clocked.atomic_mono h

/-- Every trace entry contains its exact typed input, logical reply if any, and
full retained database immediately after that event. -/
theorem run_iff (limits : Limits) (db final : Database) (inputs : List Input)
    (observations : List Observation) :
    run limits db inputs = some (observations, final) ↔
      Replay limits db inputs observations final :=
  Proofs.Servers.Redis.WireHistory.Clocked.run_iff limits db final inputs observations

theorem replay_append {limits : Limits} {db mid final : Database}
    {left right : List Input} {before after : List Observation}
    (first : Replay limits db left before mid) (suffix : Replay limits mid right after final) :
    Replay limits db (left ++ right) (before ++ after) final :=
  Proofs.Servers.Redis.WireHistory.Clocked.replay_append first suffix

theorem replay_events {limits : Limits} {db final : Database} {inputs : List Input}
    {observations : List Observation} (h : Replay limits db inputs observations final) :
    observations.map Observation.event = inputs :=
  Proofs.Servers.Redis.WireHistory.Clocked.replay_events h

theorem interleave_iff (schedule : Schedule) (calls : History Data.ClockedStore.Command)
    (inputs : List Input) :
    interleave schedule calls = some inputs ↔ Interleaves schedule calls inputs :=
  Proofs.Servers.Redis.WireHistory.Clocked.interleave_iff schedule calls inputs

theorem runWire_iff (limits : Limits) (db final : Database) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) :
    runWire limits db clients schedule = some (observations, final) ↔
      wireReplay limits db clients schedule observations final :=
  Proofs.Servers.Redis.WireHistory.Clocked.runWire_iff limits db final clients schedule observations

/-- The supplied schedule determines every observation and the full final database. -/
theorem wireReplay_unique {limits : Limits} {db final₁ final₂ : Database}
    {clients : List ClientLog} {schedule : Schedule} {observations₁ observations₂ : List Observation}
    (first : wireReplay limits db clients schedule observations₁ final₁)
    (second : wireReplay limits db clients schedule observations₂ final₂) :
    observations₁ = observations₂ ∧ final₁ = final₂ := by
  exact Prod.mk.inj (Option.some.inj (((runWire_iff ..).mpr first).symm.trans ((runWire_iff ..).mpr second)))

/-- The call projection is exactly the selected SC order with its original
metadata. The second projection preserves each time and sample position and value. -/
theorem wireReplay_order {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    ∃ history order, decodeHistory limits clients = some history ∧
      SCOrder history order ∧ observations.filterMap (Event.call? ∘ Observation.event) = order ∧
      observations.map (Event.map (fun _ => ()) ∘ Observation.event) =
        schedule.map (Event.map fun _ => ()) :=
  Proofs.Servers.Redis.WireHistory.Clocked.wireReplay_order h

theorem wireReplay_ids {limits : Limits} {db final : Database} {clients : List ClientLog}
    {schedule : Schedule} {observations : List Observation}
    (h : wireReplay limits db clients schedule observations final) :
    ((observations.filterMap (Event.call? ∘ Observation.event)).map Invocation.id).Perm
      (clients.flatMap (fun log => log.slots.map Slot.id)) :=
  Proofs.Servers.Redis.WireHistory.Clocked.wireReplay_ids h

end Silmaril.Servers.Redis.WireHistory.Clocked

end
