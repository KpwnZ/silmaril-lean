module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Foundation.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Foundation

open Data (Limits)
open Data.TypedExec (ActionReply)

abbrev Request := WireHistory.Foundation.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.Foundation.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Foundation.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.Foundation.decode

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Foundation.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Foundation.decode (WireHistory.Foundation.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Foundation
