module

public import Silmaril.Servers.Redis.Data.Stream.AddMaxLen.Defs

/-!
# Explicit-ID XADD with exact MINID in Redis OSS 8.12.0

This module adds `XADD key MINID [=] cutoff <ms>-<seq> field value [field value ...]` to the
stream model. The implicit and `=` spellings are the same typed form. The cutoff and the ID
are typed and fully explicit, the trim is exact, the key is created when missing, the
reference policy is the default KEEPREF, and streams have no consumer groups. It uses the
`Data.Stream` values and store, with no other state, and the exact MINID trim
`Value.trimMinID` of XTRIM MINID. Every `AddMaxLen.Command`, including XADD MAXLEN, exact
XTRIM MAXLEN and MINID, and every generated-ID and explicit-ID stream form, runs through
`AddMaxLen.step` unchanged.

The append and the trim are one transition. Redis runs both inside one `xaddCommand` call,
so no other command observes the stream between them. The reply is the appended ID, and the
appended ID stays the last-generated ID even when a cutoff above it removes the new entry.
A cutoff equal to the new ID keeps the new entry.

The cutoff is a typed `ID`: any pair of unsigned 64-bit components, `0-0` and the maximum
ID included. Redis decodes the cutoff token with `streamParseStrictIDOrReply` in the option
loop, before it parses the entry ID, checks the arity or looks up the key, so a malformed
cutoff fails whatever the key holds. Which byte tokens decode to which cutoff is probed, not
modeled.

Sources (`src/t_stream.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `streamParseAddOrTrimArgsOrReply` (lines 1276-1464) reads `MINID [=|~] id` with
  `streamParseStrictIDOrReply(..., missing_seq = 0, seq_given = NULL)` (lines 1316-1336).
  Exact trimming has no LIMIT (`limit = 0`). When no policy is given, the policy is KEEPREF.
* `xaddCommand` (lines 2808-2965) checks for `0-0` after parsing and before the key lookup.
  `streamTypeLookupWriteOrCreate` (lines 2651-2665) reports WRONGTYPE and creates a missing
  key. The exhausted check runs before `streamAppendItem` (lines 684-717), which rejects an
  ID that is not above `last_id`. Only after a successful append does it call `streamTrim`
  with the parsed arguments (lines 2927-2943), and it replies with the appended ID.
* `streamTrim` (lines 1036-1244) with `TRIM_STRATEGY_MINID` removes the live prefix strictly
  below the cutoff. It does not touch `last_id`.

The projection is the one of exact XTRIM MINID and XADD MAXLEN, an observational claim and
not a C refinement. The model assumes the conditions of `Data.Stream.execute`, including
its bound on entry size. It leaves out generated and partial IDs with trimming, NOMKSTREAM,
`~`, LIMIT, DELREF and ACKED, IDMP, MAXLEN and MINID together, consumer groups, the byte
grammar, dispatch, routing and replay.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

namespace AddMinID

/-- Explicit-ID XADD with exact MINID, plus every landed stream form. -/
inductive Command where
  | base (command : AddMaxLen.Command)
  /-- `XADD key MINID [=] cutoff <ms>-<seq> field value ...` with the default reference
  policy. -/
  | xaddMinID (key : Key) (cutoff : ID) (entry : Entry)
  deriving DecidableEq, Repr

/-- The handler at logical command time `now`, which only generated XADD reads. The XADD
checks are those of `Data.Stream.execute`. The typed cutoff has no check of its own. -/
def execute (now : UInt64) (store : Store) : Command → Except Error (Reply × Store)
  | .base command => AddMaxLen.execute now store command
  | .xaddMinID key cutoff entry => do
    if entry.id = ID.min then throw .streamZeroID
    let stream := (← getStream store key).getD .empty
    if stream.lastGenerated = ID.max then throw .streamIDExhausted
    if !(compare stream.lastGenerated entry.id).isLT then throw .streamIDNotIncreasing
    let next := (stream.append entry).trimMinID cutoff
    return (entry.id.reply, store.write key (some (.stream next)))

def step (now : UInt64) (store : Store) (command : Command) : Response × Store :=
  match execute now store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- A step paired with its logical command time. -/
def timedStep (store : Store) (request : UInt64 × Command) : Response × Store :=
  step request.1 store request.2

abbrev run := Redis.runSchedule timedStep

end AddMinID

end Silmaril.Servers.Redis.Data.Stream
