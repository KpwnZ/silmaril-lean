module

public import Silmaril.Servers.Redis.SortedSetArgv.Defs
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.Decoder

public section

namespace Silmaril.Servers.Redis.SortedSetArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.SortedSetArgv.name_iff word name

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.SortedSetArgv.decode_iff argv request

end Silmaril.Servers.Redis.SortedSetArgv
