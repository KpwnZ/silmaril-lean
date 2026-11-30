module

public import Silmaril.Servers.Redis.Data.TypedExec.Defs
public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import Silmaril.Servers.Redis.Data.Sets.Thms
import Silmaril.Servers.Redis.Data.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.TypedExec

open Silmaril.Servers Silmaril.Servers.Redis.Data Silmaril.Servers.Redis.Data.TypedExec

theorem batchLog_exact {fifo : List Request} {replies : List Response}
    (slots : fifo.length = replies.length) :
    (batchLog fifo replies).map State.Op.req = fifo ∧
      (batchLog fifo replies).map State.Op.resp = replies := by
  simp only [batchLog, List.mapIdx_eq_zipIdx_map, List.map_map, Function.comp_def]
  change ((fifo.zip replies).zipIdx.map fun pair => pair.1.1) = fifo ∧
    ((fifo.zip replies).zipIdx.map fun pair => pair.1.2) = replies
  have project {α : Type} (f : Request × Response → α) :
      ((fifo.zip replies).zipIdx.map fun pair => f pair.1) = (fifo.zip replies).map f := by
    rw [show (fun pair : (Request × Response) × Nat => f pair.1) = f ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst]
  exact ⟨(project Prod.fst).trans (List.map_fst_zip slots.le),
    (project Prod.snd).trans (List.map_snd_zip slots.ge)⟩

theorem error_preserves_store {limits : Limits} {initial next : Store}
    {request : Request} {reason : Error}
    (h : AdmissibleHistory.atomic limits initial request (.error reason) next) :
    next = initial := by
  rcases request with (((foundation | list) | hash) | counted) | sets
  · exact Silmaril.Servers.Redis.Data.error_preserves_store h
  · change Lists.step limits initial (.inr list) = (.error reason, next) at h
    simp only [Lists.step] at h
    split at h <;> simp_all
  · change Hash.atomic initial hash (.error reason) next at h
    unfold Hash.atomic at h
    split at h
    · exact h.2
    · obtain ⟨_, impossible, _⟩ := h
      cases impossible
  · change Hash.Counted.step initial counted = (.error reason, next) at h
    unfold Hash.Counted.step at h
    split at h <;> simp_all
  · exact Sets.error_preserves_store h

theorem legal_singletons_iff (limits : Limits) (initial final : Store)
    (log : List (State.Op Request Response)) :
    State.Legal (TypedExec.atomic limits) initial (log.map (State.Op.map .command .command)) final ↔
      State.Legal (AdmissibleHistory.atomic limits) initial log final := by
  induction log generalizing initial with
  | nil => rfl
  | cons op tail ih =>
    change (∃ next, AdmissibleHistory.atomic limits initial op.req op.resp next ∧
      State.Legal (TypedExec.atomic limits) next (tail.map (State.Op.map .command .command)) final) ↔ _
    simp only [ih, State.Legal]

theorem legal_exec_iff (limits : Limits) (initial final : Store)
    (front back : List (State.Op Action ActionReply)) (id : Nat)
    (fifo : List Request) (replies : List Response) :
    State.Legal (TypedExec.atomic limits) initial (front ++ ⟨id, .exec fifo, .exec replies⟩ :: back) final ↔
      ∃ before after, State.Legal (TypedExec.atomic limits) initial front before ∧
        fifo.length = replies.length ∧
        State.Legal (AdmissibleHistory.atomic limits) before (batchLog fifo replies) after ∧
        State.Legal (TypedExec.atomic limits) after back final := by
  induction front generalizing initial with
  | nil =>
    constructor
    · rintro ⟨after, ⟨slots, ran⟩, tail⟩
      exact ⟨initial, after, rfl, slots, ran, tail⟩
    · rintro ⟨before, after, same, slots, ran, tail⟩
      change initial = before at same
      subst before
      exact ⟨after, ⟨slots, ran⟩, tail⟩
  | cons op rest ih =>
    constructor
    · rintro ⟨next, step, ran⟩
      obtain ⟨before, after, prefixRun, slots, batch, suffixRun⟩ := (ih next).mp ran
      exact ⟨before, after, ⟨next, step, prefixRun⟩, slots, batch, suffixRun⟩
    · rintro ⟨before, after, ⟨next, step, prefixRun⟩, slots, batch, suffixRun⟩
      exact ⟨next, step, (ih next).mpr ⟨before, after, prefixRun, slots, batch, suffixRun⟩⟩

theorem replay_exec {limits : Limits} {initial final : Store}
    {history : AdmissibleHistory.Completed Action ActionReply} {choices : List Nat}
    {front back : List (State.Op Action ActionReply)} {id : Nat}
    {fifo : List Request} {replies : List Response}
    (h : AdmissibleHistory.replay (TypedExec.atomic limits) initial (history, choices)
      (front ++ ⟨id, .exec fifo, .exec replies⟩ :: back, final)) :
    ∃ before after, State.Legal (TypedExec.atomic limits) initial front before ∧
      (batchLog fifo replies).map State.Op.req = fifo ∧
      (batchLog fifo replies).map State.Op.resp = replies ∧
      State.Legal (AdmissibleHistory.atomic limits) before (batchLog fifo replies) after ∧
      State.Legal (TypedExec.atomic limits) after back final := by
  obtain ⟨_, _, _, _, legal⟩ := AdmissibleHistory.replay_sound h
  obtain ⟨before, after, prefixRun, slots, batch, suffixRun⟩ := (legal_exec_iff ..).mp legal
  obtain ⟨requests, responses⟩ := batchLog_exact slots
  exact ⟨before, after, prefixRun, requests, responses, batch, suffixRun⟩

end Silmaril.Proofs.Servers.Redis.Data.TypedExec
