module

public import Silmaril.Servers.Redis.ClockedArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.Defs

/-!
Unbatched client logs with an explicit global clock. The profile is a standalone
primary, one database, ordinary authenticated LP64 clients and valid bulk limits.
As in B1, there is no eviction, resource failure or external mutation. The
initial state supplies a nonnegative signed-64-bit millisecond snapshot and
retained entries. Each command reads the current snapshot for its entire step.
Advances explicitly supply monotone representable times. Samples explicitly name
a key, use the current time and have no reply. Time and samples occupy their
own positions in the schedule. Replay is deterministic for these inputs.

The frame and argv predicates describe complete buffered requests. Their use
for Redis replay assumes the server actually admits each frame through ingress.
The pinned positive RESP2 reader has additional LP64 arithmetic and receive bounds.

* A bulk payload must fit `proto-max-bulk-len` and `LONG_MAX - 2`. The reader
  adds the two delimiter bytes in signed arithmetic even though the setting can
  reach `LONG_MAX`.
  [Bulk setting](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4385)
  [Bulk reader](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3510-L3557)
* The header caps the count at `INT_MAX`. The reader initially allocates up to
  1024 argv pointers and grows capacity by guarded doubling, bounded by the
  original count. Its separate signed `argc * 2` ingress accounting requires
  `argc ≤ INT_MAX / 2` for defined C arithmetic.
  [Count and initial allocation](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3425-L3451)
  [Capacity growth](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3559-L3564)
  [Ingress accounting](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3599-L3604)
* The receive path checks buffered bytes plus queued argument bytes against
  `client-query-buffer-limit` before parsing the new input. The queue contributes
  zero in the unbatched profile. TCP fragmentation, pipeline buffering,
  backpressure and allocator success are outside the pure predicates.
  [Query-buffer setting](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4414)
  [Receive gate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L4172-L4188)

`Lifetime.Expiry.roundSeconds` is total on Lean's mathematical natural numbers.
For a live key with a deadline, agreement with the pinned Redis C `TTL` reply
requires remaining milliseconds ≤ `INT64_MAX - 500`. For `EXPIRETIME`, the same
bound applies to the absolute deadline in milliseconds. Redis adds 500 in signed
`long long` before dividing by 1000. `PTTL` and `PEXPIRETIME` return milliseconds
without that addition.
[Pinned expiry query helper](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L882-L904)
[Supported boundary probe](https://github.com/hiloopai/silmaril-lean/pull/6809)

Invocation/return positions describe completed calls and constrain client program
order. They do not measure clock time or constrain cross-client real-time order.
This is a model with supplied time and samples, without a wall-clock scheduler or
inference of a live server's snapshots. Each slot needs an admitted command frame.
Empty inline frames, incomplete logs and argv admission failures are excluded.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Clocked

open Data (Limits)
open Data.ClockedStore (Database)
open Lifetime (Millis)

abbrev decodeFrame (limits : Limits) := decodeFrameWithAt limits.maxBulkLen (ClockedArgv.decode limits)
abbrev decodeLog (limits : Limits) := decodeLogWithAt limits.maxBulkLen (ClockedArgv.decode limits)
abbrev Decodes (limits : Limits) := DecodesWithAt limits.maxBulkLen (ClockedArgv.Parses limits)

def decodeHistory (limits : Limits) (clients : List ClientLog) : Option (History Data.ClockedStore.Command) :=
  (completeWithAt limits.maxBulkLen (ClockedArgv.decode limits) clients (fun _ => ())).map (·.calls)

inductive Event (Call : Type) where
  | call (request : Call)
  | advance (now : Millis)
  | sample (key : Key)
  deriving Repr

def Event.map {A B : Type} (f : A → B) : Event A → Event B
  | .call request => .call (f request)
  | .advance now => .advance now
  | .sample key => .sample key

def Event.call? {A : Type} : Event A → Option A
  | .call request => some request
  | _ => none

abbrev Input := Event (Invocation Data.ClockedStore.Command)

/-- Call positions carry indices into the remaining calls, as in scSchedule?. -/
abbrev Schedule := List (Event Nat)

/-- Install the decoded call order in the call positions of the event schedule. -/
def interleave : Schedule → History Data.ClockedStore.Command → Option (List Input)
  | [], [] => some []
  | .call _ :: events, call :: calls => (interleave events calls).map (Event.call call :: ·)
  | .advance now :: events, calls => (interleave events calls).map (Event.advance now :: ·)
  | .sample key :: events, calls => (interleave events calls).map (Event.sample key :: ·)
  | _, _ => none

inductive Interleaves : Schedule → History Data.ClockedStore.Command → List Input → Prop where
  | nil : Interleaves [] [] []
  | call {index events call calls inputs} : Interleaves events calls inputs →
      Interleaves (.call index :: events) (call :: calls) (.call call :: inputs)
  | advance {now events calls inputs} : Interleaves events calls inputs →
      Interleaves (.advance now :: events) calls (.advance now :: inputs)
  | sample {key events calls inputs} : Interleaves events calls inputs →
      Interleaves (.sample key :: events) calls (.sample key :: inputs)

structure Observation where
  event : Input
  reply : Option Data.ClockedStore.Response
  after : Database

abbrev Outcome := List Observation × Database

/-- The typed atomic relation is the seam between event scheduling and
execution. A later atomic request kind can supply its own execution rule. -/
inductive Atomic (limits : Limits) : State.Atomic Database Input (Option Data.ClockedStore.Response) where
  | call {db call reply next} : Data.ClockedStore.step limits db call.command = (reply, next) →
      Atomic limits db (.call call) (some reply) next
  | advance {db now} : db.now.val ≤ now.val →
      Atomic limits db (.advance now) none (db.advance now)
  | sample {db key} : Atomic limits db (.sample key) none (db.sample key)

inductive Replay (limits : Limits) : Database → List Input → List Observation → Database → Prop where
  | nil {db} : Replay limits db [] [] db
  | cons {db event reply next inputs observations final} :
      Atomic limits db event reply next → Replay limits next inputs observations final →
      Replay limits db (event :: inputs) (⟨event, reply, next⟩ :: observations) final

def runStep (limits : Limits) (db : Database) : Input → Option (Option Data.ClockedStore.Response × Database)
  | .call call =>
    let (reply, next) := Data.ClockedStore.step limits db call.command
    some (some reply, next)
  | .advance now => if db.now.val ≤ now.val then some (none, db.advance now) else none
  | .sample key => some (none, db.sample key)

def run (limits : Limits) (db : Database) : List Input → Option Outcome
  | [] => some ([], db)
  | event :: inputs => do
    let (reply, next) ← runStep limits db event
    let (observations, final) ← run limits next inputs
    return (⟨event, reply, next⟩ :: observations, final)

def runWire (limits : Limits) (db : Database) (clients : List ClientLog)
    (schedule : Schedule) : Option Outcome := do
  let history ← decodeHistory limits clients
  let order ← Trace.scSchedule? history (schedule.filterMap Event.call?)
  let inputs ← interleave schedule order
  run limits db inputs

/-- Replay the call order selected from the framed history and the exact tape of
clock events. A rejected frame has no replay observation. A handler error is an
ordinary completed call with a logical error reply. -/
def wireReplay (limits : Limits) (db : Database) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) (final : Database) : Prop :=
  ∃ history order inputs,
    decodeHistory limits clients = some history ∧
    Trace.scSchedule? history (schedule.filterMap Event.call?) = some order ∧
    Interleaves schedule order inputs ∧ Replay limits db inputs observations final

end Silmaril.Servers.Redis.WireHistory.Clocked

end
