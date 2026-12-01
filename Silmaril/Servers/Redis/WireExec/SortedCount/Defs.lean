module

public import Silmaril.Servers.Redis.WireExec.SortedScores.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedCount.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireExec.SortedCount

open Data.Lcs (Config)

abbrev Response := SortedScores.Response
abbrev ActionReply := SortedScores.ActionReply
abbrev FrameReply := SortedScores.FrameReply
abbrev Request := SortedScores.Request
abbrev Action := SortedScores.Action
abbrev Decoded := SortedScores.Decoded

abbrev Decodes (config : Config) :=
  WireExec.DecodesWithAt config.val.maxBulkLen (WireHistory.SortedCount.Decodes config)
abbrev decodeClient (config : Config) :=
  WireExec.decodeClientWithAt config.val.maxBulkLen WireHistory.SortedCount.decode
abbrev complete (config : Config) :=
  WireExec.completeWithAt (HandlerError := WireHistory.Lcs.HandlerError)
    config.val.maxBulkLen WireHistory.SortedCount.decode

abbrev atomic := SortedScores.atomic

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog → (Nat → FrameReply) →
    List Nat → Data.AdmissibleHistory.Outcome Action ActionReply → Prop :=
  WireExec.wireReplayWithAt config.val.maxBulkLen WireHistory.SortedCount.decode
    (WireHistory.SortedCount.observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireExec.SortedCount
