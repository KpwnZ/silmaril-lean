module

public import Silmaril.Servers.Redis.PackedBitfieldArgv.Defs
import Silmaril.Proofs.Servers.Redis.PackedBitfieldArgv.Decoder

public section

namespace Silmaril.Servers.Redis.PackedBitfieldArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  by_cases first : word = Name.bitfield.token
  · subst word; cases name <;> decide
  · cases name <;> simp [name?, first]

theorem readOps_iff (args : List Bytes) (ops : List Data.PackedBitfields.Op) :
    readOps args = ops ↔ Groups args ops :=
  Proofs.Servers.Redis.PackedBitfieldArgv.readOps_iff args ops

theorem decode_iff (argv : List Bytes) (request : Data.PackedBitfields.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.PackedBitfieldArgv.decode_iff argv request name_iff

end Silmaril.Servers.Redis.PackedBitfieldArgv
