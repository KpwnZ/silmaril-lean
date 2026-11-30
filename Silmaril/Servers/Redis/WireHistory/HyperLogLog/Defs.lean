module

public import Silmaril.Servers.Redis.HllArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.HyperLogLog

open Data (Limits)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum PackedBitfields.Request Data.HyperLogLog.Command
abbrev Error := Sum PackedBitfields.Error HllArgv.Error
abbrev Response := PackedBitfields.Response

def pfaddError (reason : Data.Error) : PackedBitfields.HandlerError :=
  .inherited (.inherited reason)

def decode : List Bytes → Except Error Request :=
  routeWith PackedBitfields.decode HllArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : PackedBitfields.Parses argv request → Parses argv (.inl request)
  | pfadd {argv request} : HllArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := decodeFrameWith decode
abbrev decodeLog := decodeLogWith decode
abbrev Decodes := DecodesWith Parses
abbrev complete := completeWith (Resp := Response) decode

/-- Observe the original PFADD reply and complete store through the cumulative
error vocabulary. The configured sparse limit is fixed for the run, with Redis
default 3000 and LP64 range `[0, 2^63 - 1]`. A missing typed step stays missing. -/
def pfaddStep (limits : Limits) (sparseMaxBytes : Nat) (store : Data.Store)
    (request : Data.HyperLogLog.Command) : Option (Response × Data.Store) :=
  (Data.HyperLogLog.step limits sparseMaxBytes store (.inr request)).map
    fun (reply, next) => (reply.mapError pfaddError, next)

def observedStep (limits : Limits) (sparseMaxBytes : Nat) :
    State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (PackedBitfields.observedStep limits)
    (fun store request reply next => pfaddStep limits sparseMaxBytes store request = some (reply, next))

def atomic (limits : Limits) (sparseMaxBytes : Nat) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (PackedBitfields.atomic limits)
    (Data.ResponseAdapter.atomic pfaddError
      (fun store request => Data.HyperLogLog.atomic limits sparseMaxBytes store (.inr request)))

def wireReplay (limits : Limits) (sparseMaxBytes : Nat) : Data.Store → List ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  wireReplayWith decode (observedStep limits sparseMaxBytes)

end Silmaril.Servers.Redis.WireHistory.HyperLogLog
