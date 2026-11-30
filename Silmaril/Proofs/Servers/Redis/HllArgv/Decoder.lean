module

public import Silmaril.Servers.Redis.HllArgv.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.HllArgv

open Silmaril.Servers.Redis HllArgv

theorem decode_iff (argv : List Bytes) (request : Data.HyperLogLog.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word args =>
      by_cases name : foldName word = token
      · cases args with
        | nil => simp [decode, decodeArgs, name]
        | cons key elements =>
          intro h
          have eq : Data.HyperLogLog.Command.pfadd key elements = request := by
            simpa [decode, decodeArgs, name] using h
          exact eq ▸ .pfadd name
      · simp [decode, name]
  · rintro ⟨name⟩
    simp [decode, decodeArgs, name]

theorem wrongArity_iff (argv : List Bytes) :
    decode argv = some (.error .wrongArity) ↔ ∃ word, argv = [word] ∧ foldName word = token := by
  cases argv with
  | nil => simp [decode]
  | cons word args =>
    cases args <;> by_cases name : foldName word = token <;> simp [decode, decodeArgs, name]

end Silmaril.Proofs.Servers.Redis.HllArgv
