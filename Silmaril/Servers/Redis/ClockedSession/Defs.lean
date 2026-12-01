module

public import Silmaril.Servers.Redis.Session.Defs
public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
public import Silmaril.Servers.Redis.History.Defs

/-!
Typed commands on an ordinary standalone primary in supplied server order.
Connections share one retained map per database and one millisecond snapshot
across the entire server. Each sample explicitly names a database and key.
Retained entries include overdue keys until visited. The logical view uses the
B1 lookup cutoff (`deadline < now`). Sampling and an accepted immediate expiry
assignment use `deadline ≤ now`. The B1 admitted handler profile and B2 signed
rounding premises apply when comparing with Redis.

A typed SELECT here represents execution of its handler on an already decoded
signed 32-bit index. Pinned Redis checks arity before queueing. An admitted
SELECT queues without changing selection. Its operand is validated at its
FIFO position during EXEC. A successful SELECT routes later slots and persists
on the connection. An operand error leaves selection intact and occupies its
own slot. For clean EXEC, all slots share EXEC's outer snapshot. The typed
command transition below is available to such a runner once a slot is executed.

[Pinned SELECT handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L1602-L1622)
[Pinned queue dispatch](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5137)
[Pinned EXEC loop](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L185-L257)
[Pinned snapshot acquisition](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1458)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedSession

open Data (Limits)
open Data.ClockedStore (Database Entry)
open Lifetime (Millis)

abbrev Entries := Key → Option Entry
abbrev Command := Session.Command Data.ClockedStore.Command
abbrev Request := Session.Request Data.ClockedStore.Command
abbrev Reply := Session.Reply Data.ClockedStore.Response

structure Server where
  now : Millis
  session : Session.ServerState Entries

/-- Seed all configured DBs with the supplied retained entries. Clients start in DB0. -/
def Server.init (now : Millis) (dbCount : Nat) (entries : Entries) : Server :=
  ⟨now, .init dbCount entries⟩

/-- Redis's default standalone configuration has sixteen empty databases. -/
def Server.empty (now : Millis) : Server :=
  .init now 16 (fun _ => none)

abbrev Server.WellFormed (s : Server) : Prop := s.session.WellFormed

/-- Reconstruct a B1 database at the current global snapshot. Its `store` and
`logicalStore` expose retained and lookup-visible values respectively. -/
def Server.database (s : Server) (db : Nat) : Option Database :=
  (s.session.databases db).map (fun entries => ⟨s.now, entries⟩)

def handle (limits : Limits) (now : Millis) (entries : Entries)
    (command : Data.ClockedStore.Command) : Data.ClockedStore.Response × Entries :=
  let (reply, next) := Data.ClockedStore.step limits ⟨now, entries⟩ command
  (reply, next.entries)

/-- Execute a request at the current snapshot using the issuing connection. -/
def Server.command (limits : Limits) (s : Server) (req : Request) : Reply × Server :=
  let (reply, session) := Session.stepWith (handle limits s.now) s.session req
  (reply, { s with session })

/-- Sample one explicitly supplied DB and key. A missing DB is a no-op. -/
def Server.sample (s : Server) (db : Nat) (key : Key) : Server :=
  match s.database db with
  | none => s
  | some data => { s with session := s.session.write db (data.sample key).entries }

inductive Event (Call : Type) where
  | call (call : Call)
  | advance (now : Millis)
  | sample (db : Nat) (key : Key)
  deriving Repr

abbrev Input := Event (Invocation Command)

structure Observation where
  event : Input
  reply : Option Reply
  after : Server

abbrev Outcome := List Observation × Server

/-- Advances supply a nondecreasing snapshot and leave retained entries intact.
Advances and samples are recorded with no client reply. -/
def runStep (limits : Limits) (s : Server) : Input → Option (Option Reply × Server)
  | .call call =>
    let (reply, next) := s.command limits ⟨call.client, call.command⟩
    some (some reply, next)
  | .advance now => if s.now.val ≤ now.val then some (none, { s with now }) else none
  | .sample db key => some (none, s.sample db key)

/-- Replay a supplied order of typed calls and explicit environment events. -/
def run (limits : Limits) (s : Server) : List Input → Option Outcome
  | [] => some ([], s)
  | event :: rest => do
    let (reply, next) ← runStep limits s event
    let (log, final) ← run limits next rest
    return (⟨event, reply, next⟩ :: log, final)

end Silmaril.Servers.Redis.ClockedSession

end
