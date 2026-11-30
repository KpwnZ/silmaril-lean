module

public import Silmaril.Servers.Redis.SortedSetArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.SortedSets

open Data (Limits Response)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Sum Bitmaps.Extended.Request Data.SortedSets.Command
abbrev Error := Sum Bitmaps.Extended.Error SortedSetArgv.Error

def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith Bitmaps.Extended.decode SortedSetArgv.decode Sum.inl Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Bitmaps.Extended.Parses argv request → Parses argv (.inl request)
  | sortedSet {argv request} : SortedSetArgv.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (Bitmaps.Extended.observedStep limits) Data.SortedSets.atomic

def atomic (limits : Limits) : State.Atomic Data.Store Request Response :=
  Data.Sequential.sumAtomic (Bitmaps.Extended.atomic limits) Data.SortedSets.atomic

def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.SortedSets
