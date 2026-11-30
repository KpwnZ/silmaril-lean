module

public import Silmaril.Servers.Redis.Trace.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Trace

open Silmaril.Servers.Redis Silmaril.Servers

private theorem perm_of_split {remaining before after : History} {index : Nat} {first : Invocation}
    (found : List.splitAt index remaining = (before, first :: after)) :
    (first :: (before ++ after)).Perm remaining := by
  rw [List.splitAt_eq] at found
  have joined := congrArg (fun parts : History × History => parts.1 ++ parts.2) found
  change remaining.take index ++ remaining.drop index = before ++ first :: after at joined
  rw [List.take_append_drop] at joined
  rw [joined]
  exact List.perm_middle.symm

private theorem schedule_sound {remaining order : History} {choices : List Nat}
    (accepted : Redis.Trace.schedule? remaining choices = some order) :
    order.Perm remaining ∧ order.Pairwise (fun first second => ¬ second.Precedes first) ∧
      choices.length = order.length := by
  induction choices generalizing remaining order with
  | nil =>
    cases remaining with
    | nil =>
      change some [] = some order at accepted
      cases accepted
      exact ⟨.rfl, .nil, rfl⟩
    | cons _ _ =>
      change none = some order at accepted
      cases accepted
  | cons index choices ih =>
    cases found : List.splitAt index remaining with
    | mk before suffix =>
      cases suffix with
      | nil =>
        simp only [Redis.Trace.schedule?, found] at accepted
        cases accepted
      | cons first after =>
        simp only [Redis.Trace.schedule?, found] at accepted
        split at accepted
        next enabled =>
          obtain ⟨tail, decoded, rfl⟩ := Option.map_eq_some_iff.mp accepted
          obtain ⟨perm, ordered, count⟩ := ih decoded
          exact ⟨(perm.cons first).trans (perm_of_split found),
            ordered.cons (fun later member => enabled later (perm.mem_iff.mp member)),
            congrArg (· + 1) count⟩
        next _ => cases accepted

private theorem schedule_complete {remaining order : History} (perm : order.Perm remaining)
    (ordered : order.Pairwise (fun first second => ¬ second.Precedes first)) :
    ∃ choices, Redis.Trace.schedule? remaining choices = some order := by
  induction order generalizing remaining with
  | nil =>
    have empty := perm.symm.eq_nil
    subst remaining
    exact ⟨[], rfl⟩
  | cons first tail ih =>
    have member : first ∈ remaining := perm.mem_iff.mp (by simp)
    obtain ⟨before, after, rfl⟩ := List.append_of_mem member
    have tailPerm : tail.Perm (before ++ after) := (perm.trans List.perm_middle).cons_inv
    obtain ⟨respectsHead, respectsTail⟩ := List.pairwise_cons.mp ordered
    have enabled : ∀ later ∈ before ++ after, ¬ later.Precedes first :=
      fun later member => respectsHead later (tailPerm.mem_iff.mpr member)
    obtain ⟨choices, accepted⟩ := ih tailPerm respectsTail
    refine ⟨before.length :: choices, ?_⟩
    simp only [Redis.Trace.schedule?, List.splitAt_eq, List.take_left, List.drop_left,
      ite_eq_left enabled, accepted, Option.map_some]

theorem run_sound {store : Store} {history : History} {choices : List Nat} {outcome : Observation}
    (accepted : Redis.Trace.run store history choices = some outcome) :
    concurrent store history outcome ∧ choices.length = history.length := by
  unfold Redis.Trace.run at accepted
  split at accepted
  next valid =>
    obtain ⟨order, decoded, observed⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨perm, ordered, count⟩ := schedule_sound decoded
    exact ⟨⟨order, ⟨valid, perm, ordered⟩, observed⟩, count.trans perm.length_eq⟩
  next _ => cases accepted

theorem run_complete {store : Store} {history : History} {outcome : Observation}
    (observed : concurrent store history outcome) :
    ∃ choices, Redis.Trace.run store history choices = some outcome := by
  obtain ⟨order, ⟨valid, perm, ordered⟩, result⟩ := observed
  obtain ⟨choices, decoded⟩ := schedule_complete perm ordered
  exact ⟨choices, by simp [Redis.Trace.run, valid, decoded, result]⟩

end Silmaril.Proofs.Servers.Redis.Trace
