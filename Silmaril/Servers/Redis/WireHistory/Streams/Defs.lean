module

public import Silmaril.Servers.Redis.StreamArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedSets.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Streams

open Data (Limits Response)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum SortedSets.Request Data.Stream.Command
abbrev Error := Sum SortedSets.Error StreamArgv.Error

def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith SortedSets.decode StreamArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : SortedSets.Parses argv request → Parses argv (.inl request)
  | stream {argv request} : StreamArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (SortedSets.observedStep limits) Data.Stream.atomic

def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (SortedSets.atomic limits) Data.Stream.atomic

def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.Streams
