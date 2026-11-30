module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Trace

local instance (history : History) : Decidable history.Valid := by
  unfold History.Valid
  infer_instance

local instance (earlier later : Invocation) : Decidable (earlier.Precedes later) := by
  unfold Invocation.Precedes
  infer_instance

/-- Decode zero-based indices into the current remaining history. Erasing a choice preserves
the relative order of the remaining entries. A request is enabled if no request left after its
removal precedes it. Success consumes both lists exactly.
Use `run` to validate the completed history before decoding. -/
def schedule? : History → List Nat → Option History
  | [], [] => some []
  | _ :: _, [] => none
  | remaining, index :: choices =>
    match List.splitAt index remaining with
    | (_, []) => none
    | (before, first :: after) =>
      let rest := before ++ after
      if ∀ later ∈ rest, ¬ later.Precedes first then
        (schedule? rest choices).map (first :: ·)
      else none

/-- Validate the completed history and the entire choice trace, then execute the selected
commands. The initial and ending stores are executable lookup functions. A run from
`Store.empty` builds its ending store by finite functional updates. -/
def run (store : Store) (history : History) (choices : List Nat) : Option Observation :=
  if history.Valid then
    (schedule? history choices).map fun order =>
      Redis.run store (order.map fun request => (request.id, request.command))
  else none

end Silmaril.Servers.Redis.Trace

end
