module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.Keyspace.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.Keyspace

open Data (Limits)
open Data.TypedExec (ActionReply)

abbrev Request := WireHistory.Keyspace.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.Keyspace.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.Keyspace.decode
abbrev complete := WireExec.completeWith (HandlerError := Data.Error) WireHistory.Keyspace.decode

def atomic (limits : Limits) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.Keyspace.atomic limits)

def wireReplay (limits : Limits) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.Keyspace.decode (WireHistory.Keyspace.observedStep limits)

end Silmaril.Servers.Redis.WireExec.Keyspace
