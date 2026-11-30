module

public import Silmaril.Servers.Redis.KeyspaceArgv.Defs
import Silmaril.Proofs.Servers.Redis.KeyspaceArgv.Decoder

public section

namespace Silmaril.Servers.Redis.KeyspaceArgv

/-- Lookup recognizes exactly the seven folded name tokens. -/
theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.KeyspaceArgv.name_iff word name

theorem wrongArity_iff (name : Name) (args : List Bytes) :
    decodeArgs name args = .error (.wrongArity name) ↔
      match name with
      | .exists | .unlink | .touch => args.isEmpty
      | .type => args.length ≠ 1
      | .rename | .renamenx => args.length ≠ 2
      | .copy => args.length < 2 :=
  Proofs.Servers.Redis.KeyspaceArgv.wrongArity_iff name args

theorem copyOptions_iff (source destination : Bytes) (options : List Bytes) :
    decodeArgs .copy (source :: destination :: options) = .error .copyOptions ↔
      match options with
      | [] => False
      | [word] => foldName word ≠ replaceToken
      | _ => True :=
  Proofs.Servers.Redis.KeyspaceArgv.copyOptions_iff source destination options

/-- An admitted argv preserves the raw keys, their order and the normalized COPY flag. -/
theorem decode_iff (argv : List Bytes) (request : Data.Keyspace.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.KeyspaceArgv.decode_iff argv request

end Silmaril.Servers.Redis.KeyspaceArgv
