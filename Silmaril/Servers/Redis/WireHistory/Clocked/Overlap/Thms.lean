module

public import Silmaril.Servers.Redis.WireHistory.Clocked.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Clocked.Overlap.Foundation

public section

namespace Silmaril.Servers.Redis.WireHistory.Clocked

open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)
open Data.AdmissibleHistory (Completed)

theorem step_foundation (limits : Limits) (now : Millis) (store : Data.Store)
    (request : FoundationCall) :
    Data.ClockedStore.step limits (Database.ofStore now store) request.toClocked =
      let (reply, next) := Data.step limits store request.toData
      (reply.mapError Data.ClockedStore.Error.data, Database.ofStore now next) :=
  Proofs.Servers.Redis.WireHistory.Clocked.Overlap.step_foundation limits now store request

/-- On an initially persistent store, the foundation fragment projects to the
unclocked atomic handlers. Advance and sample disappear from the projected log. -/
theorem replay_foundation {limits : Limits} {now : Millis} {store : Data.Store}
    {inputs : List FoundationInput} {observations : List Observation} {final : Database}
    (h : Replay limits (Database.ofStore now store) (inputs.map FoundationInput.toClocked)
      observations final) :
    ∃ next, final = Database.ofStore final.now next ∧
      State.Legal (Foundation.observedStep limits) store (foundationLog inputs observations) next ∧
      (foundationLog inputs observations).map (fun op => (op.id, op.req)) =
        (foundationOrder inputs).schedule :=
  Proofs.Servers.Redis.WireHistory.Clocked.Overlap.replay_foundation h

/-- On the common clean foundation wire fragment, with the same scheduled calls
and concrete replies, the projected trace replays at the same choices in the
landed unclocked profile. The entire final store agrees and all entries are persistent. -/
theorem foundation_wireReplay {limits : Limits} {now : Millis} {store : Data.Store}
    {clients : List ClientLog} {schedule : Schedule} {inputs : List FoundationInput}
    {observations : List Observation} {final : Database} {reply : Nat → Data.Response}
    {history : Completed Foundation.Request Data.Response}
    (clocked : wireReplay limits (Database.ofStore now store) clients schedule observations final)
    (typed : observations.map Observation.event = inputs.map FoundationInput.toClocked)
    (clean : Foundation.complete clients reply = some history)
    (ordered : Trace.scSchedule? history.calls (schedule.filterMap Event.call?) =
      some (foundationOrder inputs))
    (recorded : MatchesReplies reply (foundationLog inputs observations)) :
    final = Database.ofStore final.now final.store ∧
      Foundation.wireReplay limits store clients reply (schedule.filterMap Event.call?)
        (foundationLog inputs observations, final.store) :=
  Proofs.Servers.Redis.WireHistory.Clocked.Overlap.foundation_wireReplay clocked typed clean ordered recorded

end Silmaril.Servers.Redis.WireHistory.Clocked

end
