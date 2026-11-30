module

public import Silmaril.Servers.Redis.KeyspaceArgv.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.KeyspaceArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.KeyspaceArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun (n : Name) => decide (word = n.token)) h)
  · rintro rfl
    cases name <;> rfl

theorem wrongArity_iff (name : Name) (args : List Bytes) :
    decodeArgs name args = .error (.wrongArity name) ↔
      match name with
      | .exists | .unlink | .touch => args.isEmpty
      | .type => args.length ≠ 1
      | .rename | .renamenx => args.length ≠ 2
      | .copy => args.length < 2 := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    cases name <;> simp [decodeArgs]
  split <;> simp_all

theorem copyOptions_iff (source destination : Bytes) (options : List Bytes) :
    decodeArgs .copy (source :: destination :: options) = .error .copyOptions ↔
      match options with
      | [] => False
      | [word] => foldName word ≠ replaceToken
      | _ => True := by
  rcases options with _ | ⟨word, _ | ⟨next, rest⟩⟩ <;> simp [decodeArgs]

private theorem args_sound {name : Name} {args : List Bytes} {request : Data.Keyspace.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · cases h
    exact .exists
  · cases h
    exact .type
  · cases h
    exact .rename
  · cases h
    exact .renamenx
  · cases h
    exact .copy
  · split at h
    · split at h
      · rename_i flag
        cases h
        exact .copyReplace flag
      · cases h
    · cases h
  · cases h
    exact .unlink
  · cases h
    exact .touch
  · cases h

private theorem args_complete {name : Name} {args : List Bytes} {request : Data.Keyspace.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | copyReplace flag => simp [decodeArgs, flag]
  | _ => rfl

theorem decode_iff (argv : List Bytes) (request : Data.Keyspace.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · intro h
    cases argv with
    | nil => cases h
    | cons word args =>
      obtain ⟨name, selected, parsed⟩ := Option.map_eq_some_iff.mp h
      exact .command ((name_iff ..).mp selected) (args_sound parsed)
  · rintro ⟨token, args⟩
    exact Option.map_eq_some_iff.mpr ⟨_, (name_iff ..).mpr token, args_complete args⟩

end Silmaril.Proofs.Servers.Redis.KeyspaceArgv
