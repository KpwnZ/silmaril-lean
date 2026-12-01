module

public import Silmaril.Servers.Redis.SortedSetArgv.Count.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedScores.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.SortedCount

open Data.Lcs (Config)
open Data.AdmissibleHistory (Outcome)

abbrev Request := SortedScores.Request
abbrev Error := Sum SortedScores.Error SortedSetArgv.Count.Error
abbrev Response := SortedScores.Response
abbrev ofSortedSet := SortedScores.ofSortedSet
abbrev response := SortedScores.response

def decode : List Bytes → Except Error Request :=
  routeWith SortedScores.decode SortedSetArgv.Count.decode id ofSortedSet

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : SortedScores.Parses argv request → Parses argv request
  | count {argv request} : SortedSetArgv.Count.Parses argv request → Parses argv (ofSortedSet request)

abbrev decodeFrame (config : Config) := decodeFrameWithAt config.val.maxBulkLen decode
abbrev decodeLog (config : Config) := decodeLogWithAt config.val.maxBulkLen decode
abbrev Decodes (config : Config) := DecodesWithAt config.val.maxBulkLen Parses
abbrev complete (config : Config) := completeWithAt (Resp := Response) config.val.maxBulkLen decode

abbrev observedStep := SortedScores.observedStep
abbrev atomic := SortedScores.atomic

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  wireReplayWithAt config.val.maxBulkLen decode (observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireHistory.SortedCount
