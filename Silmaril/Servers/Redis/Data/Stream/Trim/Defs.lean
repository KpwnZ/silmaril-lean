module

public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs

/-!
# Exact XTRIM MAXLEN in Redis OSS 8.12.0

This module adds `XTRIM key MAXLEN [=] count` to the stream model. The implicit and `=`
spellings are the same typed form. The model keeps the default reference policy and works
on group-free streams. It uses the `Data.Stream` values and store, with no other state.
Every `Generated.Command`, including the explicit-ID stream forms, runs through
`Generated.step` unchanged.

Sources (`src/t_stream.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `streamParseAddOrTrimArgsOrReply` (lines 1276-1464) parses MAXLEN with
  `getLongLongFromObjectOrReply` before the key lookup. Exact trimming has no LIMIT
  (`limit = 0`). When no policy is given, the policy is KEEPREF.
* `xtrimCommand` (lines 5615-5652) replies 0 for a missing key and WRONGTYPE for other
  types. It replies with the number of deleted entries and never deletes the key.
* `streamTrim` (lines 1036-1244) removes the oldest live entries, whole nodes or single
  entries, until `length <= maxlen`. It does not touch `last_id`.

The projection is sound for this fragment. Within the admitted commands (explicit and
generated XADD, XLEN, XRANGE, XREVRANGE, XDEL, exact XTRIM MAXLEN and the landed
non-stream data commands), XADD reads only `last_id` and the live entries, the range
commands and XLEN read only the live entries, and the trim reads only the live count and
order. Node layout, tombstones, `first_id`, `max_deleted_entry_id` and `entries_added`
are read only by commands outside the fragment: XINFO, XSETID, consumer groups and
approximate trimming.

The model assumes the conditions of `Data.Stream.execute`. A count outside the signed
64-bit range errors before the lookup. The model leaves out negative counts, which Redis
rejects with a dedicated error that `Data.Error` does not have. It also leaves out MINID,
`~`, LIMIT, DELREF and ACKED, consumer groups, trimming options on XADD, the byte grammar,
dispatch, routing and replay.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

/-- Exact MAXLEN trimming keeps the newest `maxlen` live entries, in order. It keeps the
last-generated ID, even when no entry is left. -/
def Value.trimMaxLen (value : Value) (maxlen : Nat) : Value :=
  { value with entries := value.entries.drop (value.entries.length - maxlen) }

namespace Trim

/-- Exact `XTRIM MAXLEN`, plus every generated-ID and explicit-ID stream form. -/
inductive Command where
  | base (command : Generated.Command)
  /-- `XTRIM key MAXLEN [=] maxlen` with the default reference policy. -/
  | xtrimMaxLen (key : Key) (maxlen : Nat)
  deriving DecidableEq, Repr

/-- The handler at logical command time `now`, which only generated XADD reads. -/
def execute (now : UInt64) (store : Store) : Command → Except Error (Reply × Store)
  | .base command => Generated.execute now store command
  | .xtrimMaxLen key maxlen => do
    checkInteger maxlen
    let some stream ← getStream store key | return (.integer 0, store)
    let removed := stream.entries.length - maxlen
    if removed = 0 then return (.integer 0, store)
    return (.integer removed, store.write key (some (.stream (stream.trimMaxLen maxlen))))

def step (now : UInt64) (store : Store) (command : Command) : Response × Store :=
  match execute now store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- A step paired with its logical command time. -/
def timedStep (store : Store) (request : UInt64 × Command) : Response × Store :=
  step request.1 store request.2

abbrev run := Redis.runSchedule timedStep

end Trim

end Silmaril.Servers.Redis.Data.Stream
