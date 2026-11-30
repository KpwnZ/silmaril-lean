module

public import Silmaril.Servers.Redis.ArrayArgv.Defs
import Silmaril.Proofs.Servers.Redis.ArrayArgv.Decoder

public section

namespace Silmaril.Servers.Redis.ArrayArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.ArrayArgv.name_iff word name

theorem index_iff (word : Bytes) (value : Int) :
    index? word = some value ↔ Grammar.Index word value :=
  Proofs.Servers.Redis.ArrayArgv.index_iff word value

theorem decode_iff (argv : List Bytes) (request : Data.Arrays.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.ArrayArgv.decode_iff argv request

end Silmaril.Servers.Redis.ArrayArgv
