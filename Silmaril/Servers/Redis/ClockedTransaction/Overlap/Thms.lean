module

public import Silmaril.Servers.Redis.ClockedTransaction.Overlap.Defs
public import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap.Clean
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap.CleanWire
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap.Legacy

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Overlap

open Data (Limits)
open Lifetime (Millis)
open ClockedSession (Server)
open ClockedSession.Wire (Schedule shape)

/-- Every accepted B3 clean tape lifts with its exact replies, FIFO invocations,
per-slot stores and selections, snapshots, and ending state. -/
theorem replay_b3 {limits : Limits} {s final : ClockedSession.Wire.State} {events : List Clean.Input}
    {log : List ClockedSession.Wire.Observation}
    (h : ClockedSession.Wire.Replay limits s events log final) :
    run limits (Clean.liftState s) (events.map Clean.liftInput) =
      some (log.map Clean.liftObservation, Clean.liftState final) :=
  Proofs.Servers.Redis.ClockedTransaction.Overlap.replay_b3 h

/-- Flatten B3 layouts without changing bytes, frame slots or client IDs.
The bulk bound admits inline MULTI and EXEC under B4's argv limit. -/
theorem framed_b3 {limits : Limits} (bound : 5 ≤ limits.maxBulkLen)
    {clients : List WireExec.ClientLog} {history : History ClockedSession.Wire.Action}
    (h : ClockedSession.Wire.Framed limits clients history) :
    Wire.Framed limits (clients.map Clean.liftClientLog)
      (history.map (Invocation.map Clean.liftAction)) :=
  Proofs.Servers.Redis.ClockedTransaction.Overlap.framed_b3 bound h

/-- A framed B3 replay has a B4 choice trace with the same outer event positions
and preserves the exact lifted observations. -/
theorem wireReplay_b3 {limits : Limits} (bound : 5 ≤ limits.maxBulkLen)
    {s : Server} {clients : List WireExec.ClientLog} {schedule : Schedule}
    {log : List ClockedSession.Wire.Observation} {final : ClockedSession.Wire.State}
    (h : ClockedSession.Wire.wireReplay limits s clients schedule log final) :
    ∃ choices : Schedule, choices.map shape = schedule.map shape ∧
      Wire.runWire limits s (clients.map Clean.liftClientLog) choices =
        some (log.map Clean.liftObservation, Clean.liftState final) :=
  Proofs.Servers.Redis.ClockedTransaction.Overlap.wireReplay_b3 bound h

/-- The typed legacy bridge uses persistent initial entries, a fixed snapshot
and the legacy command and rejection types. The caller supplies frame
positions, also for any pending legacy queue entries. -/
theorem dispatch_legacy (limits : Limits) (position : Legacy.Position) (now : Millis) (s : Legacy.Server)
    (call : Legacy.Call) :
    let result := dispatch limits (Legacy.liftState position now s) (Legacy.liftCall position call)
    let expected := s.dispatch call.2.1 (Legacy.toRequest call.1 call.2.2)
    (result.1, result.2.2) = (Legacy.liftReply expected.1, Legacy.liftState position now expected.2) :=
  Proofs.Servers.Redis.ClockedTransaction.Overlap.dispatch_legacy limits position now s call

theorem run_legacy (limits : Limits) (position : Legacy.Position) (now : Millis) (s : Legacy.Server)
    (calls : List Legacy.Call) :
    ∃ log final, run limits (Legacy.liftState position now s) (Legacy.tape position calls) = some (log, final) ∧
      let expected := s.run (Legacy.schedule calls)
      Legacy.observedReplies log =
          expected.1.map (fun op => (op.id, op.req.1, some (Legacy.liftReply op.resp))) ∧
        final = Legacy.liftState position now expected.2 :=
  Proofs.Servers.Redis.ClockedTransaction.Overlap.run_legacy limits position now s calls

end Silmaril.Servers.Redis.ClockedTransaction.Overlap

end
