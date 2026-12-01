module

public import Silmaril.Servers.Redis.SortedSetArgv.Add.Defs
public import Silmaril.Servers.Redis.WireHistory.SortedCount.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.SortedAdd

open Data.Lcs (Config)
open Data.AdmissibleHistory (Outcome)

abbrev Request := SortedCount.Request
abbrev Error := Sum SortedCount.Error SortedSetArgv.Add.Error
abbrev Response := SortedCount.Response
abbrev ofSortedSet := SortedCount.ofSortedSet
abbrev response := SortedCount.response

def decode : List Bytes → Except Error Request :=
  routeWith SortedCount.decode SortedSetArgv.Add.decode id ofSortedSet

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : SortedCount.Parses argv request → Parses argv request
  | add {argv request} : SortedSetArgv.Add.Parses argv request → Parses argv (ofSortedSet request)

abbrev decodeFrame (config : Config) := decodeFrameWithAt config.val.maxBulkLen decode
abbrev decodeLog (config : Config) := decodeLogWithAt config.val.maxBulkLen decode
abbrev Decodes (config : Config) := DecodesWithAt config.val.maxBulkLen Parses
abbrev complete (config : Config) := completeWithAt (Resp := Response) config.val.maxBulkLen decode

abbrev observedStep := SortedCount.observedStep
abbrev atomic := SortedCount.atomic

def wireReplay (config : Config) (sparseMaxBytes : Nat) : Data.Store → List ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  wireReplayWithAt config.val.maxBulkLen decode (observedStep config sparseMaxBytes)

end Silmaril.Servers.Redis.WireHistory.SortedAdd
