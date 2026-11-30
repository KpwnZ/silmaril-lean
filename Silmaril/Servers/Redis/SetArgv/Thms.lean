module

public import Silmaril.Servers.Redis.SetArgv.Defs
import Silmaril.Proofs.Servers.Redis.SetArgv.Decoder
import Silmaril.Servers.Redis.Data.Sets.Thms

public section

namespace Silmaril.Servers.Redis.SetArgv

/-- Lookup recognizes exactly the uppercase byte token for the name. -/
theorem lookup_name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.SetArgv.lookup_name_iff word name

/-- The decoder accepts exactly the grammatical argv for the returned typed command. -/
theorem decode_iff (argv : List Bytes) (request : Data.Sets.Command) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.SetArgv.decode_iff argv request

/-- An accepted frame consumes exactly its grammatical prefix and admits exactly the
existing handler's response and next-store pairs, with their choices intact. -/
theorem driveFrame_executed_iff (store : Data.Store) (bytes rest : Bytes)
    (request : Data.Sets.Command) (reply : Data.Response) (next : Data.Store) :
    driveFrame store bytes (.ok (.executed request reply, rest)) next ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        Data.Sets.atomic store request reply next :=
  Proofs.Servers.Redis.SetArgv.driveFrame_executed_iff store bytes rest request reply next

/-- An argv rejection consumes exactly one frame and preserves the store. -/
theorem driveFrame_rejected_iff (store : Data.Store) (bytes rest : Bytes)
    (reason : Error) (next : Data.Store) :
    driveFrame store bytes (.ok (.rejected reason, rest)) next ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store :=
  Proofs.Servers.Redis.SetArgv.driveFrame_rejected_iff store bytes rest reason next

/-- A framing failure retains the entire input and store. -/
theorem driveFrame_blocked_iff (store : Data.Store) (bytes retained : Bytes)
    (reason : Resp.FramingError) (next : Data.Store) :
    driveFrame store bytes (.error (reason, retained)) next ↔
      Wire.readFrame bytes = .error reason ∧ retained = bytes ∧ next = store :=
  Proofs.Servers.Redis.SetArgv.driveFrame_blocked_iff store bytes retained reason next

/-- A handler error consumes its accepted frame and preserves the store. -/
theorem driveFrame_handler_error {store next : Data.Store} {bytes rest : Bytes}
    {request : Data.Sets.Command} {reason : Data.Error}
    (h : driveFrame store bytes (.ok (.executed request (.error reason), rest)) next) :
    next = store := by
  obtain ⟨_, _, _, _, _, handled⟩ := (driveFrame_executed_iff ..).mp h
  exact Data.Sets.error_preserves_store handled

end Silmaril.Servers.Redis.SetArgv
