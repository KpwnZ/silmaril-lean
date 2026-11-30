module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedSets.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.SortedSets

open Data (Limits)
open Data.TypedExec (ActionReply)

abbrev Request := WireHistory.SortedSets.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.SortedSets.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.SortedSets.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.SortedSets.decode

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.SortedSets.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.SortedSets.decode (WireHistory.SortedSets.observedStep limits)

end Silmaril.Servers.Redis.WireExec.SortedSets
