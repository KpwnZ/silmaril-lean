module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.PackedBitfields

open Data (Limits)

abbrev Response := WireHistory.PackedBitfields.Response
abbrev ActionReply := Data.TypedExec.ActionReply Response
abbrev FrameReply := WireExec.FrameReply WireHistory.PackedBitfields.HandlerError

abbrev Request := WireHistory.PackedBitfields.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.PackedBitfields.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.PackedBitfields.decode
abbrev complete :=
  WireExec.completeWith (HandlerError := WireHistory.PackedBitfields.HandlerError) WireHistory.PackedBitfields.decode

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.PackedBitfields.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.PackedBitfields.decode (WireHistory.PackedBitfields.observedStep limits)

end Silmaril.Servers.Redis.WireExec.PackedBitfields
