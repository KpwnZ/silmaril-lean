module

public import Silmaril.Servers.Redis.PackedBitfieldArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.Arrays.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.PackedBitfields

open Data (Limits)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum Arrays.Request Data.PackedBitfields.Command
abbrev Error := Sum Arrays.Error PackedBitfieldArgv.Error

/-- The cumulative reply vocabulary, with shared data errors in the inherited arm. -/
inductive HandlerError where
  | inherited (reason : Arrays.HandlerError)
  | packedSyntax
  | invalidOverflow
  | invalidEncoding
  | invalidOffset
  | readOnly
  deriving DecidableEq, Repr

abbrev Response := Except HandlerError Data.Reply

def packedError : Data.PackedBitfields.Error → HandlerError
  | .data reason => .inherited (.inherited reason)
  | .syntax => .packedSyntax
  | .invalidOverflow => .invalidOverflow
  | .invalidEncoding => .invalidEncoding
  | .invalidOffset => .invalidOffset
  | .readOnly => .readOnly

def decode : List Bytes → Except Error Request :=
  routeWith Arrays.decode PackedBitfieldArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Arrays.Parses argv request → Parses argv (.inl request)
  | packed {argv request} : PackedBitfieldArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := decodeFrameWith decode
abbrev decodeLog := decodeLogWith decode
abbrev Decodes := DecodesWith Parses
abbrev complete := completeWith (Resp := Response) decode

def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic
    (Data.ResponseAdapter.atomic HandlerError.inherited (Arrays.observedStep limits))
    (Data.ResponseAdapter.atomic packedError (Data.PackedBitfields.atomic limits))

def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic
    (Data.ResponseAdapter.atomic HandlerError.inherited (Arrays.atomic limits))
    (Data.ResponseAdapter.atomic packedError (Data.PackedBitfields.atomic limits))

def wireReplay (limits : Limits) : Data.Store → List ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.PackedBitfields
