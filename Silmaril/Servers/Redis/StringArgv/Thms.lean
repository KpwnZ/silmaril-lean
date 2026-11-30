module

public import Silmaril.Servers.Redis.StringArgv.Defs
import Silmaril.Proofs.Servers.Redis.StringArgv.Decoder
import Silmaril.Servers.Redis.Data.Strings.Thms

public section

namespace Silmaril.Servers.Redis.StringArgv

/-- Reading an even-length tail preserves pair order and multiplicity. -/
theorem pairs_iff {args : List Bytes} {pairs : List (Key × Bytes)} :
    Internal.readPairs args [] = some pairs ↔ Grammar.Pairs args pairs :=
  Proofs.Servers.Redis.StringArgv.pairs_iff

/-- The decoder accepts exactly the grammatical argv for the returned typed command. -/
theorem decode_iff (argv : List Bytes) (request : Data.Strings.Command) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.StringArgv.decode_iff argv request

/-- Execution consumes exactly the grammatical prefix and produces the typed handler outcome. -/
theorem driveFrame_executed_iff (store : Data.Store) (bytes rest : Bytes)
    (request : Data.Strings.Command) (reply : Data.Response) (next : Data.Store) :
    driveFrame store bytes = (.ok (.executed request reply, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        Data.Strings.step store request = (reply, next) :=
  Proofs.Servers.Redis.StringArgv.driveFrame_executed_iff store bytes rest request reply next

/-- An argv rejection consumes exactly its frame and preserves the store and suffix. -/
theorem driveFrame_rejected_iff (store : Data.Store) (bytes rest : Bytes)
    (reason : Error) (next : Data.Store) :
    driveFrame store bytes = (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store :=
  Proofs.Servers.Redis.StringArgv.driveFrame_rejected_iff store bytes rest reason next

/-- Incomplete and invalid framing retain the full input and store. -/
theorem driveFrame_blocked (store : Data.Store) {bytes : Bytes} {reason : Resp.FramingError}
    (h : Wire.readFrame bytes = .error reason) :
    driveFrame store bytes = (.error (reason, bytes), store) := by
  simp [driveFrame, h]

/-- A handler error consumes an accepted frame and preserves the store. -/
theorem driveFrame_handler_error {store next : Data.Store} {bytes rest : Bytes}
    {request : Data.Strings.Command} {reason : Data.Error}
    (h : driveFrame store bytes = (.ok (.executed request (.error reason), rest), next)) :
    next = store := by
  obtain ⟨_, _, _, _, _, handled⟩ := (driveFrame_executed_iff ..).mp h
  exact Data.Strings.error_preserves_store handled

end Silmaril.Servers.Redis.StringArgv
