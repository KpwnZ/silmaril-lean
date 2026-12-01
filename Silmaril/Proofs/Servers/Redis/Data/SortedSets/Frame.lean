module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.SortedSets.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.SortedSets

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Store)
open Silmaril.Servers.Redis.Data.SortedSets

theorem zrem_frame (store : Store) (key other : Key) (member : Bytes) (more : List Bytes)
    (hne : other ≠ key) : (step store (.zrem key member more)).2 other = store other := by
  simp only [step, execute]
  cases read store key with
  | error _ => rfl
  | ok members =>
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · rfl
    · unfold write
      split <;> simp [Store.write, hne]

end Silmaril.Proofs.Servers.Redis.Data.SortedSets
