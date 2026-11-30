module

public import Silmaril.Servers.Redis.WireExec.Bitmaps.Defs
public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Bitmaps.Extended

open Data (Limits)
open Data.TypedExec (ActionReply)

abbrev Request := WireHistory.Bitmaps.Extended.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.Bitmaps.Extended.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Bitmaps.Extended.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.Bitmaps.Extended.decode

abbrev atomic := Bitmaps.atomic

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Bitmaps.Extended.decode (WireHistory.Bitmaps.Extended.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Bitmaps.Extended
