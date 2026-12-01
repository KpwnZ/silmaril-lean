module

public import Silmaril.Servers.Redis.ClockedSession.Overlap.Defs
import Silmaril.Servers.Redis.WireHistory.Clocked.Thms
import Silmaril.Proofs.Servers.Redis.ClockedSession.Overlap.Replay

public section

namespace Silmaril.Servers.Redis.ClockedSession.Overlap

open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)

/-- Exact B2A typed replay on the one-database fragment. The lifting admits any
B2 initial retained database, including deadlines, and retains the entire
invocation, reply, clock and retained post-state at every event. Both runners
reject the same decreasing advances. -/
theorem run_b2 (limits : Limits) (db : Database) (inputs : List B2Input) :
    run limits (ofB2 db) (inputs.map liftB2) =
      (WireHistory.Clocked.run limits db inputs).map
        (fun (log, final) => (log.map liftB2Observation, ofB2 final)) :=
  Proofs.Servers.Redis.ClockedSession.Overlap.run_b2 limits db inputs

/-- A B2 typed replay yields its exact lifted run, including traces supplied by
the B2B EXEC-to-B2A projection. Transaction administration is outside this tape. -/
theorem run_of_b2_replay {limits : Limits} {db final : Database} {inputs : List B2Input}
    {log : List WireHistory.Clocked.Observation}
    (h : WireHistory.Clocked.Replay limits db inputs log final) :
    run limits (ofB2 db) (inputs.map liftB2) = some (log.map liftB2Observation, ofB2 final) := by
  rw [run_b2, (WireHistory.Clocked.run_iff limits db final inputs log).2 h]
  rfl

theorem command_ofSession (limits : Limits) (now : Millis) (s : Session.ServerState Store)
    (req : Session.Request Redis.Command) :
    (ofSession now s).command limits ⟨req.conn, liftCommand req.command⟩ =
      let (reply, next) := Session.step s req
      (liftReply reply, ofSession now next) :=
  Proofs.Servers.Redis.ClockedSession.Overlap.command_ofSession limits now s req

/-- From persistent legacy entries, SELECT/PING/ECHO and the core data commands
agree with legacy Session. Monotone advances and arbitrary explicit samples may
be interleaved. The bridge preserves client occurrence IDs, logical replies,
all connection selections and the complete retained final store map. -/
theorem run_legacy (limits : Limits) (now : Millis) (s : Session.ServerState Store)
    (tape : List LegacyInput) (ordered : ClockOrdered now tape) :
    ∃ log final,
      run limits (ofSession now s) (tape.map liftLegacy) = some (log, final) ∧
      let (legacyLog, legacyFinal) := Session.run s (legacySchedule tape)
      clientReplies log = legacyLog.map (fun op => (op.id, liftReply op.resp)) ∧
        final = ofSession final.now legacyFinal :=
  Proofs.Servers.Redis.ClockedSession.Overlap.run_legacy limits now s tape ordered

end Silmaril.Servers.Redis.ClockedSession.Overlap
