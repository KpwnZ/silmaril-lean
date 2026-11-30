module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Strings.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Strings

open Data (Limits Response)

abbrev Request := WireHistory.Strings.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Batch := WireExec.Batch Request
abbrev Decoded := WireExec.Decoded Request

abbrev CommandPrefix := WireExec.CommandPrefixWith WireHistory.Strings.Decodes
abbrev Decodes := WireExec.DecodesWith WireHistory.Strings.Decodes
abbrev decodePrefix := WireExec.decodePrefixWith WireHistory.Strings.decode
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Strings.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.Strings.decode

/-- One atomic outer operation, built from the mixed typed singleton handler. -/
def atomic (limits : Limits) : State.Atomic Data.Store Action Data.TypedExec.ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Strings.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action Data.TypedExec.ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Strings.decode (WireHistory.Strings.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Strings
