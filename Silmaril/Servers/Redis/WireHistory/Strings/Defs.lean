module

public import Silmaril.Servers.Redis.WireHistory.Defs
public import Silmaril.Servers.Redis.StringArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Strings

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

abbrev Request := Sum WireHistory.Request Data.Strings.Command

inductive Error where
  | legacy (reason : WireHistory.Error)
  | string (reason : StringArgv.Error)
  deriving DecidableEq, Repr

/-- The original router owns all its recognized names, including malformed forms.
Only an unsupported name is offered to the string decoder. -/
def decode (argv : List Bytes) : Except Error Request :=
  match WireHistory.decode argv with
  | .error .unsupportedCommand => ((StringArgv.decode argv).map Sum.inr).mapError Error.string
  | result => (result.map Sum.inl).mapError Error.legacy

/-- The union of the original and binary string argv grammars. -/
inductive Parses : List Bytes → Request → Prop where
  | legacy {argv request} : WireHistory.Parses argv request → Parses argv (.inl request)
  | string {argv request} : StringArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

/-- Interpret successful router dispatches on the shared store. The original
router still checks set choices and observes concrete hash enumeration orders. -/
def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (WireHistory.observedStep limits) (State.Atomic.ofFun Data.Strings.step)

/-- The sum of the standalone typed handler relations. -/
def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (Data.AdmissibleHistory.atomic limits) Data.Strings.atomic

/-- Replay clean unbatched client logs using recorded replies at the original slot IDs. -/
def wireReplay (limits : Limits) (initial : Data.Store) (clients : List WireHistory.ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response) : Prop :=
  ∃ history, complete clients reply = some history ∧
    Data.AdmissibleHistory.replay (observedStep limits) initial (history, choices) outcome

end Silmaril.Servers.Redis.WireHistory.Strings

end
