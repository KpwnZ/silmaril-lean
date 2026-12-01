module

public import Silmaril.Servers.Redis.ClockedSession.Defs
public import Silmaril.Servers.Redis.WireHistory.Clocked.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedSession

open Data.ClockedStore (Database embedLifetime embedLifetimeReply)
open Lifetime (Millis)

namespace Overlap

abbrev B2Input := WireHistory.Clocked.Input

/-- B2's complete retained state occupies DB0, including arbitrary deadlines
and overdue entries. Every connection selects DB0. -/
def ofB2 (db : Database) : Server := .init db.now 1 db.entries

def liftB2 : B2Input → Input
  | .call call => .call (call.map .data)
  | .advance now => .advance now
  | .sample key => .sample 0 key

def liftB2Observation (obs : WireHistory.Clocked.Observation) : Observation :=
  ⟨liftB2 obs.event, obs.reply.map .data, ofB2 obs.after⟩

abbrev LegacyInput := Event (Invocation (Session.Command Redis.Command))

/-- Embed the entire legacy session with persistent entries, retaining every
connection's selection and the exact domain of the database map. -/
def ofSession (now : Millis) (s : Session.ServerState Store) : Server :=
  ⟨now, ⟨s.dbCount,
    fun db => (s.databases db).map fun store =>
      (embedLifetime (Lifetime.Database.ofStore now store)).entries,
    s.connections⟩⟩

def liftCommand : Session.Command Redis.Command → Command
  | .select index => .select index
  | .ping message => .ping message
  | .echo message => .echo message
  | .data command => .data (.ofCore command)

def liftLegacy : LegacyInput → Input
  | .call call => .call (call.map liftCommand)
  | .advance now => .advance now
  | .sample db key => .sample db key

def liftReply : Session.Reply Redis.Reply → Reply
  | .ok => .ok
  | .pong => .pong
  | .bulk message => .bulk message
  | .data reply => .data (embedLifetimeReply (Lifetime.Reply.ofCore reply))
  | .error reason => .error reason

/-- Legacy replay consumes the same calls in the same order, erasing clock and sample events. -/
def legacySchedule (tape : List LegacyInput) : List (Nat × Session.Request Redis.Command) :=
  tape.filterMap fun
    | .call call => some (call.id, ⟨call.client, call.command⟩)
    | _ => none

def clientReplies (log : List Observation) : List (Nat × Reply) :=
  log.filterMap fun obs => match obs.event with
    | .call call => obs.reply.map fun reply => (call.id, reply)
    | _ => none

/-- The model accepts equal or increasing snapshots, starting at the supplied time. -/
def ClockOrdered (now : Millis) : List LegacyInput → Prop
  | [] => True
  | .advance next :: rest => now.val ≤ next.val ∧ ClockOrdered next rest
  | _ :: rest => ClockOrdered now rest

end Overlap
end Silmaril.Servers.Redis.ClockedSession

end
