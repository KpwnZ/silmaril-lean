module

public import Silmaril.Servers.Redis.Data.Stream.Value

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream

open Silmaril.Servers.Redis.Data.Stream

theorem valid_append {value : Value} {entry : Entry} (h : value.Valid)
    (nonzero : compare ID.min entry.id = .lt)
    (advance : compare value.lastGenerated entry.id = .lt) : (value.append entry).Valid := by
  constructor
  · rw [Value.append, List.pairwise_append]
    refine ⟨h.1, by simp, ?_⟩
    intro old hm new hn
    have he : new = entry := by simpa using hn
    subst new
    exact Std.TransCmp.lt_of_isLE_of_lt (h.2 old hm).2 advance
  · intro item hm
    rcases List.mem_append.mp hm with old | added
    · obtain ⟨positive, prior⟩ := h.2 item old
      have earlier := Std.TransCmp.lt_of_isLE_of_lt prior advance
      exact ⟨positive, by simp [Value.append, earlier]⟩
    · have he : item = entry := by simpa using added
      subst item
      exact ⟨nonzero, by simp [Value.append, Std.ReflOrd.compare_self]⟩

end Silmaril.Proofs.Servers.Redis.Data.Stream
