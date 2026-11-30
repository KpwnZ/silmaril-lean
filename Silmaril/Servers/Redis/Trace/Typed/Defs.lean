module

public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Trace.Typed

open Data (Response)
open Data.AdmissibleHistory (Request Completed Outcome)

/-- Finite initial bindings. Missing keys start absent and the last binding for a key wins.
All existing `Data.Value` constructors are admitted, including values of the wrong type
for a particular request. -/
def initialStore (bindings : List (Key × Data.Value)) : Data.Store :=
  let newestFirst := bindings.reverse
  fun key => newestFirst.lookup key

/-- The decoded fragment consists of HGETALL and SPOP with an explicit nonnegative LP64 count. -/
inductive Supported : Request → Prop where
  | hgetall (key : Key) : Supported (.inl (.inl (.inr (.hgetall key))))
  | spop (key : Key) (count : Int) (lower : 0 ≤ count) (upper : count < 2 ^ 63) :
      Supported (.inr (.spop key (some count)))

/-- Local witnesses are indexed by position in the chosen server order. -/
inductive Choice where
  | hashOrder (entries : List Data.Hash.Field)
  | sample (members : List Bytes)
  deriving Repr

/-- Realize one local witness using the landed handlers. A handler error keeps its normal
reply and store and ignores the witness payload. The witness constructor must still match. -/
def stepWith (store : Data.Store) (request : Request) (choice : Choice) :
    Option (Response × Data.Store) :=
  match request, choice with
  | .inl (.inl (.inr (.hgetall key))), .hashOrder order =>
    match Data.Hash.execute store (.hgetall key) with
    | .error reason => some (.error reason, store)
    | .ok (.permutation entries .pairs, next) =>
      if order.isPerm entries then some (.ok (Data.Hash.Projection.pairs.reply order), next)
      else none
    | _ => none
  | .inr (.spop key (some count)), .sample members =>
    if 0 ≤ count ∧ count < 2 ^ 63 then Data.Sets.stepWith store (.spop key (some count)) members
    else none
  | _, _ => none

namespace Internal

def bulkItems? : List Data.Reply → Option (List Bytes)
  | [] => some []
  | .bulk bytes :: rest => (bulkItems? rest).map (bytes :: ·)
  | _ => none

/-- This fragment's replies are errors or flat arrays of bulk values. Compare their full
contents in order, including empty bulk strings and empty arrays. -/
def matchesReply (actual recorded : Response) : Bool :=
  match actual, recorded with
  | .error reason, .error expected => decide (reason = expected)
  | .ok (.array actual), .ok (.array recorded) =>
    match bulkItems? actual, bulkItems? recorded with
    | some bytes, some expected => decide (bytes = expected)
    | _, _ => false
  | _, _ => false

def runOrder (recorded : Nat → Response) (store : Data.Store) :
    History Request → List Choice → Option (Outcome Request Response)
  | [], [] => some ([], store)
  | call :: tail, choice :: choices =>
    match stepWith store call.command choice with
    | none => none
    | some (reply, next) =>
      if matchesReply reply (recorded call.id) then
        (runOrder recorded next tail choices).map fun (log, final) =>
          (⟨call.id, call.command, reply⟩ :: log, final)
      else none
  | _, _ => none

end Internal

/-- Check a closed completed history in client program order and realize one local witness per
scheduled call. The result contains the original IDs, exact checked replies and whole final store.
Both choice lists must be consumed exactly. -/
def run (bindings : List (Key × Data.Value)) (history : Completed Request Response)
    (schedule : List Nat) (choices : List Choice) : Option (Outcome Request Response) := do
  let order ← scSchedule? history.calls schedule
  Internal.runOrder history.reply (initialStore bindings) order choices

end Silmaril.Servers.Redis.Trace.Typed

end
