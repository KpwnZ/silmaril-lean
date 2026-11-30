module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.HyperLogLog

open Data (Limits)

abbrev Response := WireHistory.HyperLogLog.Response
abbrev ActionReply := Data.TypedExec.ActionReply Response
abbrev FrameReply := WireExec.FrameReply WireHistory.PackedBitfields.HandlerError

abbrev Request := WireHistory.HyperLogLog.Request
abbrev Action := Data.TypedExec.Action Request
abbrev Decoded := WireExec.Decoded Request

abbrev Decodes := WireExec.DecodesWith WireHistory.HyperLogLog.Decodes
abbrev decodeClient := WireExec.decodeClientWith WireHistory.HyperLogLog.decode
/-- Validate the recorded frames and reply shape. Replay also requires a legal
handler transition at each scheduled slot, including each partial PFADD. -/
abbrev complete :=
  WireExec.completeWith
    (HandlerError := WireHistory.PackedBitfields.HandlerError) WireHistory.HyperLogLog.decode

def atomic (limits : Limits) (sparseMaxBytes : Nat) : State.Atomic Data.Store Action ActionReply :=
  Data.TypedExec.atomicWith (WireHistory.HyperLogLog.atomic limits sparseMaxBytes)

def wireReplay (limits : Limits) (sparseMaxBytes : Nat) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWith WireHistory.HyperLogLog.decode
    (WireHistory.HyperLogLog.observedStep limits sparseMaxBytes)

end Silmaril.Servers.Redis.WireExec.HyperLogLog
