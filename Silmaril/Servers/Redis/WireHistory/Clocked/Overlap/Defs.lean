module

public import Silmaril.Servers.Redis.WireHistory.Clocked.Defs
public import Silmaril.Servers.Redis.WireHistory.Foundation.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Clocked

/-- The proved wire projection uses the shared `Data.Command` route for GET,
plain SET, variadic DEL and LPUSH, scalar LPOP, APPEND, GETRANGE and SETRANGE,
with admission in both frame profiles. Both decoders also admit SUBSTR on
common inputs. Clocked translates it to GETRANGE, and Foundation routes it
through Strings, outside this projection. -/
inductive FoundationCall where
  | value (key : Key) (command : Data.ClockedStore.ValueCommand)
  | del (key : Key) (more : List Key)

def FoundationCall.toClocked : FoundationCall → Data.ClockedStore.Command
  | .value key command => .at key (.value command)
  | .del key more => .del key more

def FoundationCall.toData : FoundationCall → Data.Command
  | .value key command => command.toData key
  | .del key more => .del key more

abbrev FoundationInput := Event (Invocation FoundationCall)

def FoundationInput.toClocked : FoundationInput → Input :=
  Event.map (Invocation.map FoundationCall.toClocked)

def foundationOrder (inputs : List FoundationInput) : History Foundation.Request :=
  (inputs.filterMap Event.call?).map (Invocation.map (Foundation.ofFoundation ∘ FoundationCall.toData))

/-- Drop the clock events and unwrap data handler errors. Imported clocked replies
from this overlap have exactly one projected operation per call. -/
def foundationLog (inputs : List FoundationInput) (observations : List Observation) :
    List (State.Op Foundation.Request Data.Response) :=
  (inputs.zip observations).filterMap fun
    | (.call call, ⟨_, some (.ok reply), _⟩) =>
        some ⟨call.id, Foundation.ofFoundation call.command.toData, .ok reply⟩
    | (.call call, ⟨_, some (.error (.data error)), _⟩) =>
        some ⟨call.id, Foundation.ofFoundation call.command.toData, .error error⟩
    | _ => none

end Silmaril.Servers.Redis.WireHistory.Clocked

end
