module

public import Silmaril.Servers.Redis.FoundationArgv.Defs
import Silmaril.Proofs.Servers.Redis.FoundationArgv.Decoder

public section

namespace Silmaril.Servers.Redis.FoundationArgv

/-- A successful selected route agrees with the legacy or foundation argv grammar. -/
theorem decode_iff (argv : List Bytes) (request : Data.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.FoundationArgv.decode_iff argv request

end Silmaril.Servers.Redis.FoundationArgv
