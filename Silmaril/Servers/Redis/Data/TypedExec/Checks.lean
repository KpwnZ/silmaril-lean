module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.Data.TypedExec.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Mathlib.Data.List.Permutation

namespace Silmaril.Servers.Redis.Data.TypedExec

open AdmissibleHistory (admissible Completed replay replay_complete replay_sound serialLog)

private def items : Key := [108]
private def hashKey : Key := [104]
private def setKey : Key := [115]
private def firstField : Hash.Field := ([97], [49])
private def secondField : Hash.Field := ([98], [50])
private def push (value : Bytes) : Request :=
  .inl (.inl (.inl (Sequential.ofData (.lpush items value []))))
private def len (key : Key) : Request := .inl (.inl (.inl (Sequential.ofList (.llen key))))
private def hash (command : Hash.Command) : Request := .inl (.inl (.inr command))

private def fifo : List Request :=
  [push [120], hash (.hset hashKey firstField [secondField]), len hashKey,
    hash (.hgetall hashKey), .inr (.sadd setKey [109] []), push [121]]

private def replies (reverse : Bool) : List Response :=
  [.ok (.integer 1), .ok (.integer 2), .error .wrongType,
    .ok (Hash.Projection.pairs.reply
      (if reverse then [firstField, secondField] else [secondField, firstField])),
    .ok (.integer 1), .ok (.integer 2)]

private def afterPush : Store := Store.empty.write items (some (.list [120] []))

private def afterHash : Store :=
  afterPush.write hashKey (some (.hash ⟨[secondField, firstField], by decide, by decide⟩))

private def afterSet : Store :=
  afterHash.write setKey (some (.memberSet ⟨[[109]], by decide, by decide⟩))

private def ending : Store := afterSet.write items (some (.list [121] [[120]]))

private theorem mixedBatch (reverse : Bool) :
    atomic Limits.default Store.empty (.exec fifo) (.exec (replies reverse)) ending := by
  refine ⟨rfl, afterPush, rfl, afterHash, ⟨_, rfl, rfl, rfl⟩, afterHash, rfl,
    afterHash, ?_, afterSet, ⟨[], rfl⟩, ending, rfl, rfl⟩
  refine ⟨_, rfl, ?_, rfl⟩
  cases reverse
  · exact ⟨[secondField, firstField], .refl _, rfl⟩
  · exact ⟨[firstField, secondField], .swap _ _ [], rfl⟩

example (initial : Store) : atomic Limits.default initial (.exec []) (.exec []) initial :=
  ⟨rfl, rfl⟩

example (final : Store) :
    ¬ atomic Limits.default Store.empty (.exec fifo) (.exec []) final :=
  fun h => by cases h.1

private def batch : Invocation Action := ⟨7, 0, .exec fifo, 0, 3⟩
private def observer : Invocation Action := ⟨8, 1, .command (len items), 1, 2⟩
private def history (reverse : Bool) (observed : Int) : Completed Action ActionReply :=
  ⟨[observer, batch], fun id =>
    if id = 7 then .exec (replies reverse) else .command (.ok (.integer observed))⟩

private theorem mixedReplay (reverse : Bool) :
    replay (atomic Limits.default) Store.empty (history reverse 2, [1, 0])
      (serialLog (history reverse 2).reply [batch, observer], ending) :=
  ⟨[batch, observer], rfl, rfl, .cons (mixedBatch reverse) (.cons rfl (.nil ending))⟩

example (reverse : Bool) :
    admissible (atomic Limits.default) Store.empty (history reverse 2)
      (serialLog (history reverse 2).reply [batch, observer], ending) :=
  replay_sound (mixedReplay reverse)

example (reverse : Bool) :
    replay (atomic Limits.default) Store.empty (history reverse 0, [0, 0])
      (serialLog (history reverse 0).reply [observer, batch], ending) :=
  ⟨[observer, batch], rfl, rfl, .cons rfl (.cons (mixedBatch reverse) (.nil ending))⟩

private theorem lengthReadPreserves {initial final : Store} {n : Int}
    (h : atomic Limits.default initial observer.command (.command (.ok (.integer n))) final) :
    final = initial := by
  change Lists.step Limits.default initial (.inr (.llen items)) = (.ok (.integer n), final) at h
  simp only [Lists.step, Lists.execute, Bind.bind, Except.bind, Pure.pure] at h
  cases read : Lists.readList initial items <;> simp_all [Except.pure]

-- One push alone gives length one. The two whole-action orders cannot expose it.
example : AdmissibleHistory.atomic Limits.default afterPush (len items) (.ok (.integer 1)) afterPush :=
  rfl

example (reverse : Bool) (log : List (State.Op Action ActionReply)) :
    ¬ admissible (atomic Limits.default) Store.empty (history reverse 1) (log, ending) := by
  intro admitted
  obtain ⟨_, order, decoded, rfl, ran⟩ := replay_complete admitted
  have perm := (Redis.Trace.scSchedule_sound decoded).1.2.1
  rcases List.perm_pair.mp perm with rfl | rfl
  · cases ran with
    | cons read _ =>
      change Lists.step Limits.default Store.empty (.inr (.llen items)) =
        (.ok (.integer 1), _) at read
      cases read
  · cases ran with
    | cons _ tail =>
      cases tail with
      | cons read done =>
        cases done
        have same := lengthReadPreserves read
        rw [← same] at read
        change Lists.step Limits.default ending (.inr (.llen items)) =
          (.ok (.integer 1), ending) at read
        cases read

end Silmaril.Servers.Redis.Data.TypedExec
