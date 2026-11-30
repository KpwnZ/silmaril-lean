module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Rank

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Fair
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule)

theorem pending_without_selection {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (omitted : j + 1 ∉ schedule) :
    ∃ matched s', MatchesSchedule schedule matched ∧ Finite.Steps m.sourceProgram s matched s' ∧
      Pending m fs j parent child pt ps ct cs t' s' ∧ j + 1 ∉ matched := by
  induction run generalizing s with
  | refl => exact ⟨[], s, .nil, .refl, pending, by simp⟩
  | @cons _ _ _ i _ schedule head _ ih =>
    simp only [List.mem_cons, not_or] at omitted
    obtain ⟨_, n, mid, first, pending', _, _⟩ :=
      Finite.pending_step programs policy split pending safe (Ne.symm omitted.1) head
    obtain ⟨matched, s', aligned, rest, pending'', noSelect⟩ :=
      ih pending' (Finite.reachable_safe safe first) omitted.2
    exact ⟨_, s', .cons n aligned, Finite.append first rest, pending'',
      fun mem => (List.mem_append.mp mem).elim (fun h => omitted.1 (List.eq_of_mem_replicate h)) noSelect⟩

private theorem settled_prefix {m : Model} {fs : List Footprint} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Aliases.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ matched s', MatchesSchedule schedule matched ∧ Finite.Steps m.sourceProgram s matched s' ∧
      Aliases.Related m fs t' s' := by
  induction run generalizing s with
  | refl => exact ⟨[], s, .nil, .refl, related⟩
  | cons head _ ih =>
    obtain ⟨_, n, mid, first, after, _⟩ := Finite.match_settled_step programs policy related safe head
    obtain ⟨tail, s', aligned, rest, related'⟩ := ih after (Finite.reachable_safe safe first)
    exact ⟨_, s', .cons n aligned, Finite.append first rest, related'⟩

private theorem split_first {program : OpenCall.Program} {p q : Pool} {schedule : List Nat} {i : Nat}
    (run : Finite.Steps program p schedule q) (selected : i ∈ schedule) :
    ∃ before after pre born spawned, schedule = before ++ i :: after ∧ i ∉ before ∧
      Finite.Steps program p before pre ∧ Step program pre i spawned born ∧ Finite.Steps program born after q := by
  induction run with
  | refl => simp at selected
  | @cons p next last j spawned tail edge rest ih =>
    by_cases same : j = i
    · subst j
      exact ⟨[], tail, p, next, spawned, rfl, by simp, .refl, edge, rest⟩
    · have later : i ∈ tail := (List.mem_cons.mp selected).resolve_left (Ne.symm same)
      obtain ⟨before, after, pre, born, spawn, order, first, prefixRun, birth, suffixRun⟩ := ih later
      exact ⟨j :: before, after, pre, born, spawn, congrArg (j :: ·) order,
        fun h => (List.mem_cons.mp h).elim (Ne.symm same) first, .cons edge prefixRun, birth, suffixRun⟩

theorem match_birth {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (selected : j + 1 ∈ schedule) :
    Nonempty (BirthRound m fs j parent child ct cs t s t' schedule) := by
  obtain ⟨before, after, preT, bornT, _, order, first, beforeT, birth, afterT⟩ := split_first run selected
  obtain ⟨sourceBefore, preS, beforeAligned, beforeS, pending', noSourceBirth⟩ :=
    pending_without_selection programs policy split pending safe beforeT first
  obtain ⟨rfl, policy', bornS, paired, settled⟩ := match_peer_fork policy split pending' birth
  have safeBorn : Finite.Safe m.sourceProgram bornS := Finite.reachable_safe (Finite.reachable_safe safe beforeS)
    (Finite.Steps.cons paired.sourceStep .refl)
  obtain ⟨sourceAfter, lastS, afterAligned, afterS, settled'⟩ :=
    settled_prefix programs policy' settled safeBorn afterT
  exact ⟨⟨before, after, sourceBefore, sourceAfter, preT, preS, bornT, bornS, lastS, order, first, noSourceBirth,
    beforeT, beforeS, beforeAligned, pending'.targetLength.trans pending.targetLength.symm, pending.targetLength,
    pending.sourceLength.trans pending.targetLength.symm, birth, paired, afterT, afterS, afterAligned,
    policy', settled'⟩⟩

theorem source_match {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule) :
    MatchesSchedule schedule (round.sourceBefore ++ (j + 1) :: round.sourceAfter) ∧
      Finite.Steps m.sourceProgram s (round.sourceBefore ++ (j + 1) :: round.sourceAfter) round.lastS := by
  have after : MatchesSchedule ((j + 1) :: round.after) ((j + 1) :: round.sourceAfter) :=
    .cons 1 round.afterAligned
  have aligned := append_alignment round.beforeAligned after
  exact ⟨Eq.mpr (congrArg (MatchesSchedule · _) round.order) aligned,
    Finite.append round.beforeSource (.cons round.pairedBirth.sourceStep round.afterSource)⟩

theorem child_absent_at_start {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule) :
    t.threads[t.threads.length]? = none ∧ s.threads[t.threads.length]? = none := by
  exact ⟨List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_none (Nat.le_of_eq round.originalLength)⟩

theorem birth_lengths {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule) :
    t'.threads.length = t.threads.length + 1 ∧ round.lastS.threads.length = s.threads.length + 1 := by
  obtain ⟨_, _, _, _, frames, _⟩ := round.settled
  rw [frames.targetLength, frames.sourceLength, round.originalLength, round.baseLength]
  simp [splitFootprints]

private theorem aligned_no_selection {target source : List Nat} {i : Nat}
    (aligned : MatchesSchedule target source) (omitted : i ∉ target) : i ∉ source := by
  induction aligned with
  | nil => exact omitted
  | cons n _ ih =>
    simp only [List.mem_cons, not_or] at omitted
    intro mem
    exact (List.mem_append.mp mem).elim (fun h => omitted.1 (List.eq_of_mem_replicate h)) (ih omitted.2)

theorem child_at_boundary {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {ct cs : Source.Expr} {t s t' : Pool} {schedule : List Nat}
    (round : BirthRound m fs j parent child ct cs t s t' schedule)
    (omittedT : t.threads.length ∉ round.after) :
    t'.threads[t.threads.length]? = some (asThread ct) ∧
      round.lastS.threads[t.threads.length]? = some (asThread cs) := by
  have omittedS := aligned_no_selection round.afterAligned omittedT
  rw [← round.beforeLength] at omittedT omittedS ⊢
  obtain ⟨target, source⟩ := round.pairedBirth.childSlots
  exact ⟨(steps_other round.afterTarget (slot_bound target) omittedT).trans target,
    (steps_other round.afterSource (slot_bound source) omittedS).trans source⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair
