module

public import Silmaril.Servers.Redis.ArrayArgv.Defs
public import Silmaril.Servers.Redis.Data.ResponseAdapter.Defs
public import Silmaril.Servers.Redis.WireHistory.Streams.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Arrays

open Data (Limits)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum Streams.Request Data.Arrays.Command
abbrev Error := Sum Streams.Error ArrayArgv.Error

abbrev ofHash (request : HashArgv.Request) : Request :=
  .inl (.inl (.inl (.inl (.inl (.inl (WireHistory.ofHash request))))))

/-- The cumulative handler errors. Both sides use one WRONGTYPE error. -/
inductive HandlerError where
  | inherited (reason : Data.Error)
  | invalidArrayIndex
  | arrayIndexOverflow
  | arrayRangeTooLarge
  deriving DecidableEq, Repr

abbrev Response := Except HandlerError Data.Reply

def arrayError : Data.Arrays.Error → HandlerError
  | .wrongType => .inherited .wrongType
  | .invalidIndex => .invalidArrayIndex
  | .indexOverflow => .arrayIndexOverflow
  | .rangeTooLarge => .arrayRangeTooLarge

def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith Streams.decode ArrayArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Streams.Parses argv request → Parses argv (.inl request)
  | array {argv request} : ArrayArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic
    (Data.ResponseAdapter.atomic HandlerError.inherited (Streams.observedStep limits))
    (Data.ResponseAdapter.atomic arrayError Data.Arrays.atomic)

def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic
    (Data.ResponseAdapter.atomic HandlerError.inherited (Streams.atomic limits))
    (Data.ResponseAdapter.atomic arrayError Data.Arrays.atomic)

def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.Arrays
