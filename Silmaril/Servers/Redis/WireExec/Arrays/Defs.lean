module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Arrays.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Arrays

open Data (Limits)

abbrev Response := WireHistory.Arrays.Response
abbrev ActionReply := Data.TypedExec.ActionReply Response
abbrev FrameReply := WireExec.FrameReply WireHistory.Arrays.HandlerError

abbrev Request := WireHistory.Arrays.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.Arrays.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Arrays.decode
abbrev complete :=
  WireExec.completeWith (HandlerError := WireHistory.Arrays.HandlerError) WireHistory.Arrays.decode

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Arrays.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Arrays.decode (WireHistory.Arrays.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Arrays
