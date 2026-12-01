module

public import Silmaril.Servers.Redis.Data.Stream.TrimMinID.Defs

/-!
# Explicit-ID XADD with exact MAXLEN in Redis OSS 8.12.0

This module adds `XADD key MAXLEN [=] count <ms>-<seq> field value [field value ...]` to the
stream model. The implicit and `=` spellings are the same typed form. The ID is fully
explicit, the trim is exact, the key is created when missing, the reference policy is the
default KEEPREF, and streams have no consumer groups. It uses the `Data.Stream` values and
store, with no other state. Every `TrimMinID.Command`, including exact XTRIM MAXLEN and MINID
and every generated-ID and explicit-ID stream form, runs through `TrimMinID.step` unchanged.

The append and the trim are one transition. Redis runs both inside one `xaddCommand` call,
so no other command observes the stream between them. The reply is the appended ID, and the
appended ID stays the last-generated ID even when the trim removes the new entry.

Sources (`src/t_stream.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `streamParseAddOrTrimArgsOrReply` (lines 1276-1464) parses MAXLEN with
  `getLongLongFromObjectOrReply` in the option loop, before it parses the ID. Exact trimming
  has no LIMIT (`limit = 0`). When no policy is given, the policy is KEEPREF.
* `xaddCommand` (lines 2808-2965) checks for `0-0` after parsing and before the key lookup.
  `streamTypeLookupWriteOrCreate` (lines 2651-2665) reports WRONGTYPE and creates a missing
  key. The exhausted check runs before `streamAppendItem` (lines 684-717), which rejects an
  ID that is not above `last_id`. Only after a successful append does it call `streamTrim`
  with the parsed arguments, and it replies with the appended ID.
* `streamTrim` (lines 1036-1244) removes the oldest live entries until `length <= maxlen`.
  It does not touch `last_id`.

The projection is the one of exact XTRIM MAXLEN, an observational claim and not a C
refinement. The model assumes the conditions of `Data.Stream.execute`. A count outside the
signed 64-bit range errors before the ID is examined. The model leaves out in-range signed
negative counts, which Redis rejects with a dedicated error that `Data.Error` does not have.
It also leaves out generated and partial IDs with trimming, NOMKSTREAM, MINID on XADD, `~`,
LIMIT, DELREF and ACKED, IDMP, consumer groups, the byte grammar, dispatch, routing and
replay.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

namespace AddMaxLen

/-- Explicit-ID XADD with exact MAXLEN, plus every landed stream form. -/
inductive Command where
  | base (command : TrimMinID.Command)
  /-- `XADD key MAXLEN [=] maxlen <ms>-<seq> field value ...` with the default reference
  policy. -/
  | xaddMaxLen (key : Key) (maxlen : Nat) (entry : Entry)
  deriving DecidableEq, Repr

/-- The handler at logical command time `now`, which only generated XADD reads. The XADD
checks are those of `Data.Stream.execute`, after the count range check. -/
def execute (now : UInt64) (store : Store) : Command → Except Error (Reply × Store)
  | .base command => TrimMinID.execute now store command
  | .xaddMaxLen key maxlen entry => do
    checkInteger maxlen
    if entry.id = ID.min then throw .streamZeroID
    let stream := (← getStream store key).getD .empty
    if stream.lastGenerated = ID.max then throw .streamIDExhausted
    if !(compare stream.lastGenerated entry.id).isLT then throw .streamIDNotIncreasing
    let next := (stream.append entry).trimMaxLen maxlen
    return (entry.id.reply, store.write key (some (.stream next)))

def step (now : UInt64) (store : Store) (command : Command) : Response × Store :=
  match execute now store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- A step paired with its logical command time. -/
def timedStep (store : Store) (request : UInt64 × Command) : Response × Store :=
  step request.1 store request.2

abbrev run := Redis.runSchedule timedStep

end AddMaxLen

end Silmaril.Servers.Redis.Data.Stream
