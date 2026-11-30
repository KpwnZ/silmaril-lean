module

public import Silmaril.Servers.Redis.BitmapArgv.Extended.Defs
import Silmaril.Proofs.Servers.Redis.BitmapArgv.Extended.Decoder

public section

namespace Silmaril.Servers.Redis.BitmapArgv.Extended

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.BitmapArgv.Extended.name_iff word name

theorem operation_iff (word : Bytes) (op : Data.Bitmaps.Operation) :
    operation? word = some op ↔ ListArgv.Keyword word (operationSpelling op) :=
  Proofs.Servers.Redis.BitmapArgv.Extended.operation_iff word op

theorem readInt_iff (reason : Error) (word : Bytes) (value : Int) :
    readInt reason word = .ok value ↔ ListArgv.Grammar.Signed word value :=
  Proofs.Servers.Redis.BitmapArgv.Extended.readInt_iff reason word value

theorem readPosition_iff (tail : List Bytes) (range : Data.Bitmaps.PosRange) :
    readPosition tail = .ok range ↔ Grammar.Position tail range :=
  Proofs.Servers.Redis.BitmapArgv.Extended.readPosition_iff tail range

theorem decode_iff (argv : List Bytes) (request : Data.Bitmaps.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.BitmapArgv.Extended.decode_iff argv request

end Silmaril.Servers.Redis.BitmapArgv.Extended
