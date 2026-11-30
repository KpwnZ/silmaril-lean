module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open Example18.Entry.Interleaved.FinitePools.Fork.Fair (Covers Run RankedSimulation)
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)

private theorem source_active {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool} {i : Nat}
    (programs : RelatedPrograms m) (related : Related m fs plans t s) (live : activeAt s i) :
    activeAt t i := by
  obtain ⟨e, atSource⟩ := live
  obtain ⟨_, _, _, _, frames, _⟩ := related.framed
  have sameLength : t.threads.length = s.threads.length := by
    simpa [mask] using frames.targetLength.trans frames.sourceLength.symm
  have inTarget : i < t.threads.length := sameLength.symm ▸ (List.getElem?_eq_some_iff.mp atSource).1
  have atTarget : t.threads[i]? = some t.threads[i] :=
    List.getElem?_eq_some_iff.mpr ⟨inTarget, rfl⟩
  generalize t.threads[i] = thread at atTarget
  cases thread with
  | inl e => exact ⟨e, atTarget⟩
  | inr v =>
    obtain ⟨w, atReturned, _⟩ := Family.returns programs related atTarget
    rw [atSource] at atReturned
    cases atReturned

private def ranked {m : Model} (programs : RelatedPrograms m) (budget : Nat) :
    RankedSimulation m.targetProgram m.sourceProgram where
  related t s := ∃ fs plans, Policy m fs ∧ Related m fs plans t s ∧ t.threads.length + remaining plans = budget
  active := by
    rintro _ _ _ ⟨_, _, _, related, _⟩ live
    exact source_active programs related live
  step := by
    rintro _ _ _ _ _ ⟨fs, plans, policy, related, bound⟩ safe actual
    obtain ⟨n, fs', plans', s', run, policy', related', kept, stutter, _, _⟩ :=
      Family.ranked_match_step programs policy related safe actual
    exact ⟨n, s', run, ⟨fs', plans', policy', related', kept.trans bound⟩, stutter⟩

theorem match_covering_round {m : Model} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (programs : RelatedPrograms m) (policy : Policy m fs)
    (related : Related m fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') (coverage : Covers t schedule) :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧ Policy m fs' ∧ Related m fs' plans' t' s' ∧
      remaining plans' = 0 ∧ t'.threads.length = t.threads.length + remaining plans := by
  obtain ⟨matched, fs', plans', s', aligned, steps, policy', after, bound, survives⟩ :=
    Family.match_steps_retaining programs policy related safe run
  have spent : remaining plans' = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨cell, member, someCell⟩ := List.countP_pos_iff.mp positive
    cases cell with
    | none => cases someCell
    | some plan =>
      obtain ⟨j, inBounds, found⟩ := List.mem_iff_getElem.mp member
      have lookup := List.getElem?_eq_some_iff.mpr ⟨inBounds, found⟩
      obtain ⟨initial, omitted⟩ := survives lookup
      exact omitted (coverage (j + 1) ⟨_, (related.atPending initial).target⟩)
  exact ⟨matched, fs', plans', s', aligned, steps, policy', after, spent, by simpa [spent] using bound⟩

private theorem steps_length_le {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (run : Finite.Steps program p schedule q) : p.threads.length ≤ q.threads.length := by
  induction run with
  | refl => exact Nat.le_refl _
  | cons head _ ih =>
    cases head
    simp [replaceAndAppend, Concurrent.Pool.replace] at ih
    omega

theorem match_rounds {m : Model} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Related m fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, ∃ footprints : Nat → List Footprint, ∃ pending : Nat → Plans,
        index 0 = 0 ∧
        (∀ n, Policy m (footprints n) ∧
          Related m (footprints n) (pending n) (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining (pending n) = t.threads.length + remaining plans) ∧
        (∀ n, remaining (pending (n + 1)) = 0) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  let sim := ranked programs (t.threads.length + remaining plans)
  have initial : sim.related t s := ⟨fs, plans, policy, related, rfl⟩
  obtain ⟨source, sourceFair, index, start, boundaries, aligned⟩ :=
    Fair.match_rounds_for sim initial safe target fair
  have initialRun : Finite.Steps m.targetProgram t (target.schedule 0) (target.pool 1) := by
    simpa only [target.start] using target.steps 0
  have initialCoverage : Covers t (target.schedule 0) := by
    simpa only [target.start] using fair 0
  obtain ⟨_, _, _, _, _, _, _, _, _, firstLength⟩ :=
    match_covering_round programs policy related safe initialRun initialCoverage
  have grown (k : Nat) : (target.pool 1).threads.length ≤ (target.pool (k + 1)).threads.length := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (steps_length_le (target.steps (k + 1)))
  refine ⟨source, sourceFair, index, (fun n => (boundaries n).choose),
    (fun n => (boundaries n).choose_spec.choose), start,
    (fun n => (boundaries n).choose_spec.choose_spec), ?_, aligned⟩
  intro n
  obtain ⟨count, positive, endAt, _⟩ := aligned n
  have pastFirst : (target.pool 1).threads.length ≤ (target.pool (index (n + 1))).threads.length := by
    cases atIndex : index (n + 1) with
    | zero => omega
    | succ k => exact grown k
  change remaining ((boundaries (n + 1)).choose_spec.choose) = 0
  have budget : (target.pool (index (n + 1))).threads.length +
      remaining ((boundaries (n + 1)).choose_spec.choose) = t.threads.length + remaining plans :=
    (boundaries (n + 1)).choose_spec.choose_spec.2.2
  rw [firstLength] at pastFirst
  omega

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
