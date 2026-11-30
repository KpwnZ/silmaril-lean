module

public import Silmaril.Servers.Redis.BitmapArgv.Defs
import Silmaril.Proofs.Servers.Redis.BitmapArgv.Decoder

public section

namespace Silmaril.Servers.Redis.BitmapArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.BitmapArgv.name_iff word name

theorem readInteger_iff (reason : Error) (word : Bytes) (value : Int) :
    readInteger reason word = .ok value ↔ ListArgv.Grammar.Signed word value :=
  Proofs.Servers.Redis.BitmapArgv.readInteger_iff reason word value

theorem readUnit_iff (word : Bytes) (unit : Data.Bitmaps.RangeUnit) :
    readUnit word = .ok unit ↔ Grammar.UnitToken word unit :=
  Proofs.Servers.Redis.BitmapArgv.readUnit_iff word unit

/-- Admission keeps the key verbatim and normalizes the canonical integers and unit. -/
theorem decode_iff (argv : List Bytes) (request : Data.Bitmaps.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.BitmapArgv.decode_iff argv request

end Silmaril.Servers.Redis.BitmapArgv
