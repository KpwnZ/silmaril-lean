module

public import Silmaril.Servers.Redis.SortedSetArgv.Add.Defs
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.Add.Decoder

public section

namespace Silmaril.Servers.Redis.SortedSetArgv.Add

open Data.SortedSets (AddOptions)

theorem scan_iff (options : AddOptions) (args : List Bytes) (final : AddOptions) (tail : List Bytes) :
    scan options args = (final, tail) ↔ Grammar.Options options args final tail :=
  Proofs.Servers.Redis.SortedSetArgv.Add.scan_iff options args final tail

theorem readPairs_iff (index : Nat) (words : List (Bytes × Bytes)) (pairs : List (UInt64 × Bytes)) :
    readPairs index words = .ok pairs ↔ List.Forall₂ Grammar.Pair words pairs :=
  Proofs.Servers.Redis.SortedSetArgv.Add.readPairs_iff index words pairs

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.SortedSetArgv.Add.decode_iff argv request

end Silmaril.Servers.Redis.SortedSetArgv.Add
