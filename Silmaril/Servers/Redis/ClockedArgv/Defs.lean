module

public import Silmaril.Servers.Redis.Data.ClockedStore.Defs
public import Silmaril.Servers.Redis.FoundationArgv.Defs
public import Silmaril.Servers.Redis.SortedSetArgv.Defs
public import Silmaril.Servers.Redis.SortedSetArgv.Scores.Defs
public import Silmaril.Servers.Redis.SortedSetArgv.Count.Defs

/-!
Byte argv for the standalone, single-database LP64 clocked profile. Command names
use whole-token ASCII folding. Keys, members and string values are opaque bytes.
Core and expiry forms use Lifetime.Expiry.parse, including its raw setter arguments
and option tails. The other routes reuse the exact family parsers.

SUBSTR uses the GETRANGE grammar, as both names register getrangeCommand in the
pinned server. SET options (including KEEPTTL), SETEX, PSETEX, UNLINK, counted LPOP,
the other family forms, and the broader Redis floating-point syntax for ZCOUNT
are outside this profile. Count bounds use the family's exact integers and signed
infinity spellings, including open endpoints.

[SUBSTR registration at the Redis 8.12.0 pin](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/substr.json)

Rejection here is admission failure. Accepted setters can return option, integer
and expiry-time handler errors. The data handlers can return WRONGTYPE, canonical
range integers outside LP64 can return an integer error, and SETRANGE can return
offset and string growth errors. APPEND can return a string growth error. Malformed
range integers, unsupported ZCOUNT bounds, wrong arities and unknown command names
are excluded from replay, even where Redis would handle the command or return a command error.
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedArgv

open Data (Limits)
open ListArgv (ascii)

inductive Route where
  | expiry | foundation | scores | count | removal
  deriving DecidableEq, Repr

def route (argv : List Bytes) : Route :=
  match argv with
  | [] => .expiry
  | word :: _ =>
    let name := foldName word
    if name == ascii "SUBSTR" || name == FoundationArgv.Name.append.token ||
        name == FoundationArgv.Name.getrange.token || name == FoundationArgv.Name.setrange.token then
      .foundation
    else if (SortedSetArgv.Scores.name? name).isSome then .scores
    else if name == SortedSetArgv.Count.token then .count
    else if name == SortedSetArgv.Name.zrem.token then .removal
    else .expiry

/-- Redis registers SUBSTR as a deprecated alias with the same arity and handler. -/
def foundationArgv : List Bytes → List Bytes
  | word :: args =>
    if foldName word = ascii "SUBSTR" then FoundationArgv.Name.getrange.token :: args
    else word :: args
  | [] => []

def ofValue : Data.Command → Option Data.ClockedStore.Command
  | .append key value => some (.at key (.value (.append value)))
  | .getrange key start stop => some (.at key (.value (.getrange start stop)))
  | .setrange key offset value => some (.at key (.value (.setrange offset value)))
  | _ => none

def ofSorted : Data.SortedSets.Command → Option Data.ClockedStore.Command
  | .zscore key member => some (.at key (.sorted (.zscore member)))
  | .zmscore key member more => some (.at key (.sorted (.zmscore member more)))
  | .zcount key lower upper => some (.at key (.sorted (.zcount lower upper)))
  | .zrem key member more => some (.at key (.sorted (.zrem member more)))
  | _ => none

/-- Shared argv bounds, including on direct calls to the byte argv decoder.
The argument count cap also bounds the ZREM count below the C int limit. -/
def Fits (limits : Limits) (argv : List Bytes) : Prop :=
  argv.length ≤ Resp.maxArgumentCount ∧ ∀ arg ∈ argv, arg.length ≤ limits.maxBulkLen

instance (limits : Limits) (argv : List Bytes) : Decidable (Fits limits argv) :=
  inferInstanceAs (Decidable (_ ∧ ∀ arg ∈ argv, arg.length ≤ limits.maxBulkLen))

inductive Error where
  | limits
  | expiry (reason : Lifetime.Expiry.ParseError)
  | foundation (reason : FoundationArgv.Error)
  | scores (reason : SortedSetArgv.Scores.Error)
  | count (reason : SortedSetArgv.Count.Error)
  | removal (reason : SortedSetArgv.Error)
  | outsideProfile
  deriving DecidableEq, Repr

def liftFamily {Req Err : Type} (inject : Req → Option Data.ClockedStore.Command) (tag : Err → Error) :
    Option (Except Err Req) → Except Error Data.ClockedStore.Command
  | none => .error .outsideProfile
  | some (.error reason) => .error (tag reason)
  | some (.ok request) => (inject request).elim (.error .outsideProfile) .ok

def decode (limits : Limits) (argv : List Bytes) : Except Error Data.ClockedStore.Command :=
  if Fits limits argv then
    match route argv with
    | .expiry => ((Lifetime.Expiry.parse argv).map Data.ClockedStore.Command.ofExpiry).mapError Error.expiry
    | .foundation => liftFamily ofValue Error.foundation (FoundationArgv.decode (foundationArgv argv))
    | .scores => liftFamily ofSorted Error.scores (SortedSetArgv.Scores.decode argv)
    | .count => liftFamily ofSorted Error.count (SortedSetArgv.Count.decode argv)
    | .removal => liftFamily ofSorted Error.removal (SortedSetArgv.decode argv)
  else .error .limits

/-- Admission uses the family grammars, with the legacy expiry parser as the
authority for expiry and core forms. The projections restrict the request shapes. -/
inductive Grammar : List Bytes → Data.ClockedStore.Command → Prop where
  | expiry {argv request} : route argv = .expiry → Lifetime.Expiry.parse argv = .ok request →
      Grammar argv (Data.ClockedStore.Command.ofExpiry request)
  | foundation {argv data request} : route argv = .foundation →
      FoundationArgv.Parses (foundationArgv argv) data → ofValue data = some request →
      Grammar argv request
  | scores {argv data request} : route argv = .scores → SortedSetArgv.Scores.Parses argv data →
      ofSorted data = some request → Grammar argv request
  | count {argv data request} : route argv = .count → SortedSetArgv.Count.Parses argv data →
      ofSorted data = some request → Grammar argv request
  | removal {argv data request} : route argv = .removal → SortedSetArgv.Parses argv data →
      ofSorted data = some request → Grammar argv request

def Parses (limits : Limits) (argv : List Bytes) (request : Data.ClockedStore.Command) : Prop :=
  Fits limits argv ∧ Grammar argv request

end Silmaril.Servers.Redis.ClockedArgv

end
