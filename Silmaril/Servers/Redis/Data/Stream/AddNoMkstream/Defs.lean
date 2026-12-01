module

public import Silmaril.Servers.Redis.Data.Stream.AddMinID.Defs

/-!
# Explicit-ID XADD NOMKSTREAM with an exact trim in Redis OSS 8.12.0

This module adds

* `XADD key NOMKSTREAM MAXLEN [=] count <ms>-<seq> field value [field value ...]` and
* `XADD key NOMKSTREAM MINID [=] cutoff <ms>-<seq> field value [field value ...]`

to the stream model, with a nonnegative count or a typed cutoff, a fully explicit ID, an exact
trim, the default KEEPREF policy and no consumer groups. The implicit and `=` spellings are
one typed form. It uses the `Data.Stream` values and store, with no other state.

The handler has one path of its own. It runs the checks Redis makes before the key lookup,
and replies null without writing when the key is missing. On a present key it is the landed
atomic step `AddMaxLen.xaddMaxLen` or `AddMinID.xaddMinID`, which reports WRONGTYPE for a
non-stream value and otherwise appends and trims. The appended ID stays the last-generated
ID, and the key stays, even when the trim removes every entry. Every `AddMinID.Command`,
including plain NOMKSTREAM XADD without a trim, runs through `AddMinID.step` unchanged.

Sources (`src/t_stream.c` at 215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2):
* `streamParseAddOrTrimArgsOrReply` (lines 1276-1464) sets `no_mkstream` for NOMKSTREAM. It
  reads MAXLEN with `getLongLongFromObjectOrReply` and MINID with `streamParseStrictIDOrReply`
  in the option loop, before the entry ID. Exact trimming has no LIMIT, and the default
  policy is KEEPREF.
* `xaddCommand` (lines 2808-2965) checks the arity and then `0-0`, both before
  `streamTypeLookupWriteOrCreate(c, key, no_mkstream)` (lines 2651-2665). That lookup reports
  WRONGTYPE first, returns a present stream, and for a missing key with `no_create` replies
  null and creates nothing.

The typed checks before the lookup are the MAXLEN count range (`invalidInteger` at `2^63` and
above), then `0-0`. Byte decoding, negative counts, malformed cutoffs and IDs, option order and
arity are upstream parser facts recorded with the probe, not modeled. The model leaves out
generated and partial IDs with a trim, `~`, LIMIT, DELREF and ACKED, IDMP, MAXLEN and MINID
together, consumer groups, the byte grammar, dispatch, routing and replay.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

namespace AddNoMkstream

/-- An exact trim strategy, as Redis decodes it. -/
inductive Trim where
  /-- `MAXLEN [=] count`, a nonnegative count. -/
  | maxLen (count : Nat)
  /-- `MINID [=] cutoff`, a typed cutoff. -/
  | minID (cutoff : ID)
  deriving DecidableEq, Repr

/-- The landed trimmed XADD with the same strategy and without NOMKSTREAM. -/
def Trim.xadd (key : Key) (entry : Entry) : Trim → AddMinID.Command
  | .maxLen count => .base (.xaddMaxLen key count entry)
  | .minID cutoff => .xaddMinID key cutoff entry

/-- The typed checks Redis makes before the key lookup: the MAXLEN count range in the
option parse, then `0-0`. -/
def Trim.precheck (entry : Entry) : Trim → Except Error Unit
  | .maxLen count => do
    checkInteger count
    if entry.id = ID.min then throw .streamZeroID
  | .minID _ => if entry.id = ID.min then throw .streamZeroID else pure ()

/-- Explicit-ID XADD NOMKSTREAM with an exact trim, plus every landed stream form. -/
inductive Command where
  | base (command : AddMinID.Command)
  /-- `XADD key NOMKSTREAM (MAXLEN|MINID) [=] threshold <ms>-<seq> field value ...` with the
  default reference policy. -/
  | xaddNoMkstream (key : Key) (trim : Trim) (entry : Entry)
  deriving DecidableEq, Repr

/-- The handler at logical command time `now`, which only generated XADD reads. A present
key goes to the landed trimmed XADD. -/
def execute (now : UInt64) (store : Store) : Command → Except Error (Reply × Store)
  | .base command => AddMinID.execute now store command
  | .xaddNoMkstream key trim entry => do
    trim.precheck entry
    if (store key).isNone then return (.null, store)
    AddMinID.execute now store (trim.xadd key entry)

def step (now : UInt64) (store : Store) (command : Command) : Response × Store :=
  match execute now store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- A step paired with its logical command time. -/
def timedStep (store : Store) (request : UInt64 × Command) : Response × Store :=
  step request.1 store request.2

abbrev run := Redis.runSchedule timedStep

end AddNoMkstream

end Silmaril.Servers.Redis.Data.Stream
