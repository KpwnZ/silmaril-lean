module

public import Silmaril.Servers.Redis.KeyspaceArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.Foundation.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Keyspace

open Data (Limits Response)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum Foundation.Request Data.Keyspace.Command
abbrev Error := Sum Foundation.Error KeyspaceArgv.Error

def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith Foundation.decode KeyspaceArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Foundation.Parses argv request → Parses argv (.inl request)
  | keyspace {argv request} : KeyspaceArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (Foundation.observedStep limits) Data.Keyspace.atomic

def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (Foundation.atomic limits) Data.Keyspace.atomic

def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.Keyspace
