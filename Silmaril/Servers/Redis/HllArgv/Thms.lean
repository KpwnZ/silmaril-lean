module

public import Silmaril.Servers.Redis.HllArgv.Defs
import Silmaril.Proofs.Servers.Redis.HllArgv.Decoder

public section

namespace Silmaril.Servers.Redis.HllArgv

theorem decode_iff (argv : List Bytes) (request : Data.HyperLogLog.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.HllArgv.decode_iff argv request

theorem wrongArity_iff (argv : List Bytes) :
    decode argv = some (.error .wrongArity) ↔ ∃ word, argv = [word] ∧ foldName word = token :=
  Proofs.Servers.Redis.HllArgv.wrongArity_iff argv

end Silmaril.Servers.Redis.HllArgv
