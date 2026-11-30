module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Bitmaps

open Data (Limits)
open Data.TypedExec (ActionReply)

abbrev Request := WireHistory.Bitmaps.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.Bitmaps.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Bitmaps.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.Bitmaps.decode

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Bitmaps.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Bitmaps.decode (WireHistory.Bitmaps.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Bitmaps
