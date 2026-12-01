module

public import Silmaril.Servers.Redis.Data.Stream.Trim.Defs

/-!
# Exact XTRIM MINID in Redis OSS 8.12.0

This module adds `XTRIM key MINID [=] id` to the stream model. The implicit and `=`
spellings are the same typed form. The model keeps the default reference policy and works
on group-free streams. It uses the `Data.Stream` values and store, with no other state.
Every `Trim.Command`, including exact MAXLEN and every generated-ID and explicit-ID stream
form, runs through `Trim.step` unchanged.

The cutoff is a typed `ID`. Any pair of unsigned 64-bit components is a cutoff, including
`0-0` and the maximum ID. The byte syntax that decodes to it is outside the model:
Redis parses the token with `streamParseStrictIDOrReply` before the key lookup, so a
malformed token fails whatever the key holds. That parser rejects `-`, `+`, `*`, `<ms>-*`
and out-of-range components, and decodes an abbreviated `<ms>` as `<ms>-0`. These parser
facts are probed, not modeled.

Sources (`src/t_stream.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `streamParseAddOrTrimArgsOrReply` (lines 1276-1464) reads `MINID [=|~] id` with
  `streamParseStrictIDOrReply(..., missing_seq = 0, seq_given = NULL)`. Exact trimming has
  no LIMIT (`limit = 0`). When no policy is given, the policy is KEEPREF.
* `streamGenericParseIDOrReply` (lines 2684-2732) is that ID parser.
* `xtrimCommand` (lines 5615-5652) replies 0 for a missing key and WRONGTYPE for other
  types. It replies with the number of deleted entries and never deletes the key. It
  writes and propagates only when that number is positive.
* `streamTrim` (lines 1036-1244) with `TRIM_STRATEGY_MINID` scans nodes in ID order. It
  removes a whole node when its last ID is below the cutoff, and otherwise marks entries
  deleted until the first one whose ID is at or above the cutoff. It does not touch
  `last_id`.

The projection is the one of exact MAXLEN, an observational claim and not a C refinement.
Inside the admitted fragment (explicit and generated XADD, XLEN, XRANGE, XREVRANGE, XDEL,
exact XTRIM MAXLEN and MINID, and the landed non-stream data commands), Redis itself reads
and updates node layout, tombstones, `first_id`, `max_deleted_entry_id` and
`entries_added`. MINID in particular reads each node's last ID, which may be a tombstone,
to decide whole-node removal. None of them is an additional abstract observable here: no
reply or later result of an admitted command depends on them beyond the live entries and
`last_id`, as far as the cited source and the probes show. XINFO, XSETID, consumer groups,
approximate trimming and the trim-argument rewrite expose them, and all are outside the
fragment.

The model assumes the conditions of `Data.Stream.execute`. It leaves out `~`, LIMIT, DELREF
and ACKED, consumer groups, trimming options on XADD, the byte grammar, dispatch, routing
and replay.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

/-- `id` sorts strictly below `cutoff`. -/
def ID.below (id cutoff : ID) : Bool := compare id cutoff == .lt

/-- Exact MINID trimming drops the live prefix whose IDs are strictly below `cutoff`, as
`streamTrim` stops at the first ID at or above it. Equal IDs stay. The last-generated ID is
kept, even when no entry is left. -/
def Value.trimMinID (value : Value) (cutoff : ID) : Value :=
  { value with entries := value.entries.dropWhile (·.id.below cutoff) }

/-- The number of live entries MINID removes. -/
def Value.minIDRemoved (value : Value) (cutoff : ID) : Nat :=
  value.entries.length - (value.trimMinID cutoff).entries.length

namespace TrimMinID

/-- Exact `XTRIM MINID`, plus exact MAXLEN and every generated-ID and explicit-ID stream
form. -/
inductive Command where
  | base (command : Trim.Command)
  /-- `XTRIM key MINID [=] cutoff` with the default reference policy. -/
  | xtrimMinID (key : Key) (cutoff : ID)
  deriving DecidableEq, Repr

/-- The handler at logical command time `now`, which only generated XADD reads. -/
def execute (now : UInt64) (store : Store) : Command → Except Error (Reply × Store)
  | .base command => Trim.execute now store command
  | .xtrimMinID key cutoff => do
    let some stream ← getStream store key | return (.integer 0, store)
    let removed := stream.minIDRemoved cutoff
    if removed = 0 then return (.integer 0, store)
    return (.integer removed, store.write key (some (.stream (stream.trimMinID cutoff))))

def step (now : UInt64) (store : Store) (command : Command) : Response × Store :=
  match execute now store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- A step paired with its logical command time. -/
def timedStep (store : Store) (request : UInt64 × Command) : Response × Store :=
  step request.1 store request.2

abbrev run := Redis.runSchedule timedStep

end TrimMinID

end Silmaril.Servers.Redis.Data.Stream
