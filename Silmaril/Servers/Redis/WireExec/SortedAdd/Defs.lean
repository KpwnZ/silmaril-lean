module

public import Silmaril.Servers.Redis.WireExec.SortedCount.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedAdd.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.SortedAdd

open Data.Lcs (Config)

abbrev Response := SortedCount.Response
abbrev ActionReply := SortedCount.ActionReply
abbrev FrameReply := SortedCount.FrameReply
abbrev Request := SortedCount.Request
abbrev Action := SortedCount.Action
abbrev Decoded := SortedCount.Decoded

abbrev Decodes (config : Config) :=
  WireExec.DecodesWithAt config.val.maxBulkLen (WireHistory.SortedAdd.Decodes config)
abbrev decodeClient (config : Config) :=
  WireExec.decodeClientWithAt config.val.maxBulkLen WireHistory.SortedAdd.decode
abbrev complete (config : Config) :=
  WireExec.completeWithAt (HandlerError := WireHistory.Lcs.HandlerError)
    config.val.maxBulkLen WireHistory.SortedAdd.decode

abbrev atomic := SortedCount.atomic

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWithAt config.val.maxBulkLen WireHistory.SortedAdd.decode
    (WireHistory.SortedAdd.observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireExec.SortedAdd
