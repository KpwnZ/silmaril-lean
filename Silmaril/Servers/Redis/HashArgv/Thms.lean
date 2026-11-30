module

public import Silmaril.Servers.Redis.HashArgv.Defs
import Silmaril.Proofs.Servers.Redis.HashArgv.Decoder

public section

namespace Silmaril.Servers.Redis.HashArgv

/-- Lookup recognizes exactly the uppercase byte token for the name. -/
theorem lookup_name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = ListArgv.ascii name.spelling :=
  Proofs.Servers.Redis.HashArgv.lookup_name_iff word name

/-- Count conversion accepts exactly the bounded positive decimal grammar. -/
theorem readCount_iff (name : Name) (max : Int) (word : Bytes) (n : Nat) :
    readCount name max word = .ok n ↔ Grammar.Count max word n :=
  Proofs.Servers.Redis.HashArgv.readCount_iff name max word n

/-- Successful decoding accepts exactly the grammatical argv and returns its typed request. -/
theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.HashArgv.decode_iff argv request

/-- An executed frame has an exact grammatical prefix and follows the typed handler. -/
theorem driveFrame_executed_iff (store : Data.Store) (id : Nat) (bytes rest : Bytes)
    (request : Request) (reply : Response) (next : Data.Store) :
    driveFrame store id bytes = (.ok (.executed ⟨id, request, reply⟩, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        step store request = (reply, next) :=
  Proofs.Servers.Redis.HashArgv.driveFrame_executed_iff store id bytes rest request reply next

/-- An argv rejection consumes its own frame, retaining the suffix and the entire store. -/
theorem driveFrame_rejected_iff (store : Data.Store) (id : Nat) (bytes rest : Bytes)
    (reason : Error) (next : Data.Store) :
    driveFrame store id bytes = (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store :=
  Proofs.Servers.Redis.HashArgv.driveFrame_rejected_iff store id bytes rest reason next

/-- Incomplete and invalid framing both retain the entire input and store. -/
theorem driveFrame_blocked (store : Data.Store) (id : Nat) {bytes : Bytes}
    {reason : Resp.FramingError} (h : Wire.readFrame bytes = .error reason) :
    driveFrame store id bytes = (.error (reason, bytes), store) := by
  simp [driveFrame, h]

end Silmaril.Servers.Redis.HashArgv
