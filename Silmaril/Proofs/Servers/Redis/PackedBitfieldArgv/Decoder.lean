module

public import Silmaril.Servers.Redis.PackedBitfieldArgv.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.PackedBitfieldArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.PackedBitfieldArgv

private theorem readOps_groups (args : List Bytes) : Groups args (readOps args) := by
  cases args with
  | nil => rw [readOps]; exact .nil
  | cons word args =>
    cases h : group? word args with
    | none => simpa only [readOps, h] using Groups.malformed h
    | some group => simpa only [readOps, h] using Groups.cons h (readOps_groups group.rest)
termination_by args.length
decreasing_by exact Nat.lt_succ_of_le group.shorter

theorem readOps_iff (args : List Bytes) (ops : List Data.PackedBitfields.Op) :
    readOps args = ops ↔ Groups args ops := by
  constructor
  · rintro rfl
    exact readOps_groups args
  · intro h
    induction h with
    | nil => rw [readOps]
    | malformed h => rw [readOps, h]
    | cons h _ ih => simp only [readOps, h, ih]

theorem decode_iff (argv : List Bytes) (request : Data.PackedBitfields.Command)
    (name_iff : ∀ word name, name? word = some name ↔ word = name.token) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word tail =>
      cases h : name? (foldName word) with
      | none => simp [decode, h]
      | some name =>
        cases tail with
        | nil => simp [decode, decodeArgs, h]
        | cons key args =>
          by_cases bound : args.length ≤ maxTokens
          · intro eq
            have same : name.command key (readOps args) = request := by
              simpa [decode, decodeArgs, h, bound] using eq
            exact same ▸ .command ((name_iff ..).mp h) bound ((readOps_iff ..).mp rfl)
          · simp [decode, decodeArgs, h, bound]
  · rintro ⟨token, bound, groups⟩
    simp [decode, decodeArgs, (name_iff ..).mpr token, bound, (readOps_iff ..).mpr groups]

end Silmaril.Proofs.Servers.Redis.PackedBitfieldArgv
