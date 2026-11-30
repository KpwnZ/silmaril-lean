module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Rank

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Fair
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule physicalRank roundSchedule)

private structure AtRound (m : Model) (target : Pool) where
  pool : Pool
  fs : List Footprint
  policy : Policy m fs
  related : Finite.Related m fs target pool
  safe : Finite.Safe m.sourceProgram pool

/-- One chosen match for each target round. The source intervals can still be empty. -/
private structure Trace {m : Model} {initial : Pool} (target : Run m.targetProgram initial)
    (source : Pool) where
  atRound : (k : Nat) → AtRound m (target.pool k)
  schedule : Nat → List Nat
  start : (atRound 0).pool = source
  steps : ∀ k, Finite.Steps m.sourceProgram (atRound k).pool (schedule k) (atRound (k + 1)).pool
  aligned : ∀ k, MatchesSchedule (target.schedule k) (schedule k)
  noGrowth : ∀ k, schedule k = [] → (target.pool (k + 1)).threads.length = (target.pool k).threads.length
  ranks : ∀ k j, j < (target.pool k).threads.length → j ∉ schedule k →
    physicalRank (target.pool (k + 1)) j ≤ physicalRank (target.pool k) j ∧
      (j ∈ target.schedule k → physicalRank (target.pool (k + 1)) j < physicalRank (target.pool k) j)

private theorem trace_exists {m : Model} {t s : Pool} {fs : List Footprint}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Run m.targetProgram t) :
    Nonempty (Trace target s) := by
  let seed : AtRound m (target.pool 0) :=
    ⟨s, fs, policy, target.start.symm ▸ related, safe⟩
  let witness (k : Nat) (a : AtRound m (target.pool k)) :=
    match_ranked_steps programs a.policy a.related a.safe (target.steps k)
  let next (k : Nat) (a : AtRound m (target.pool k)) : AtRound m (target.pool (k + 1)) :=
    let evidence := (witness k a).choose_spec.choose_spec.choose_spec
    ⟨(witness k a).choose_spec.choose_spec.choose, (witness k a).choose_spec.choose, evidence.2.2.1,
      evidence.2.2.2.1, Finite.reachable_safe a.safe evidence.2.1⟩
  let configs : (k : Nat) → AtRound m (target.pool k) := Nat.rec seed next
  let evidence (k : Nat) := (witness k (configs k)).choose_spec.choose_spec.choose_spec
  exact ⟨⟨configs, fun k => (witness k (configs k)).choose, rfl, fun k => (evidence k).2.1,
    fun k => (evidence k).1, fun k => (evidence k).2.2.2.2.1, fun k => (evidence k).2.2.2.2.2⟩⟩

private theorem eventually_slot {m : Model} {t s : Pool} {target : Run m.targetProgram t}
    (programs : RelatedPrograms m) (fair : target.Fair) (trace : Trace target s)
    (k i : Nat) (active : activeAt (trace.atRound k).pool i) :
    ∃ offset, i ∈ trace.schedule (k + offset) := by
  by_cases selected : i ∈ trace.schedule k
  · exact ⟨0, selected⟩
  · obtain ⟨e, lookup⟩ := active
    have sourceBound := slot_bound lookup
    have targetActive := source_active programs (trace.atRound k).related (i := i) ⟨e, lookup⟩
    have strict := (trace.ranks k i (slot_bound targetActive.choose_spec) selected).2 (fair k i targetActive)
    have active' : activeAt (trace.atRound (k + 1)).pool i :=
      ⟨e, (steps_other (trace.steps k) sourceBound selected).trans lookup⟩
    obtain ⟨offset, covered⟩ := eventually_slot programs fair trace (k + 1) i active'
    exact ⟨1 + offset, by simpa only [Nat.add_assoc] using covered⟩
termination_by physicalRank (target.pool k) i

private theorem sum_le {slots : List Nat} {a b : Nat → Nat}
    (bounds : ∀ j ∈ slots, a j ≤ b j) : (slots.map a).sum ≤ (slots.map b).sum := by
  induction slots with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    exact Nat.add_le_add (bounds _ (by simp)) (ih fun j h => bounds j (List.mem_cons_of_mem _ h))

private theorem sum_strict {slots : List Nat} {a b : Nat → Nat}
    (bounds : ∀ j ∈ slots, a j ≤ b j) {i : Nat} (member : i ∈ slots) (strict : a i < b i) :
    (slots.map a).sum < (slots.map b).sum := by
  induction slots with
  | nil => simp at member
  | cons j js ih =>
    have tailBounds : ∀ k ∈ js, a k ≤ b k := fun k h => bounds k (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | inTail
    · exact Nat.add_lt_add_of_lt_of_le strict (sum_le tailBounds)
    · exact Nat.add_lt_add_of_le_of_lt (bounds j (by simp)) (ih tailBounds inTail)

private def totalRank (p : Pool) : Nat := ((List.range p.threads.length).map (physicalRank p)).sum

private theorem first_selection {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (run : Finite.Steps program p schedule q) (nonempty : schedule ≠ []) :
    ∃ i, i ∈ schedule ∧ activeAt p i := by
  cases run with
  | refl => exact (nonempty rfl).elim
  | cons edge _ => exact ⟨_, List.mem_cons_self, step_active edge⟩

private theorem eventually_progress {m : Model} {t s : Pool} {target : Run m.targetProgram t}
    (trace : Trace target s) (k : Nat) : ∃ offset, trace.schedule (k + offset) ≠ [] := by
  by_cases positive : trace.schedule k ≠ []
  · exact ⟨0, positive⟩
  · have empty := Classical.byContradiction positive
    obtain ⟨i, chosen, active⟩ := first_selection (target.steps k) (target.nonempty k)
    have strict : totalRank (target.pool (k + 1)) < totalRank (target.pool k) := by
      unfold totalRank
      rw [trace.noGrowth k empty]
      apply sum_strict (i := i)
      · intro j inRange
        exact (trace.ranks k j (List.mem_range.mp inRange) (by simp [empty])).1
      · exact List.mem_range.mpr (slot_bound active.choose_spec)
      · exact (trace.ranks k i (slot_bound active.choose_spec) (by simp [empty])).2 chosen
    obtain ⟨offset, next⟩ := eventually_progress trace (k + 1)
    exact ⟨1 + offset, by simpa only [Nat.add_assoc] using next⟩
termination_by totalRank (target.pool k)

private theorem mem_window {schedule : Nat → List Nat} {k count offset i : Nat}
    (within : offset < count) (selected : i ∈ schedule (k + offset)) :
    i ∈ roundSchedule schedule k count := by
  induction count generalizing k offset with
  | zero => omega
  | succ n ih =>
    cases offset with
    | zero => exact List.mem_append_left _ selected
    | succ offset =>
      exact List.mem_append_right _ (ih (k := k + 1) (offset := offset) (by omega)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using selected))

private theorem slots_bound {m : Model} {t s : Pool} {target : Run m.targetProgram t}
    (programs : RelatedPrograms m) (fair : target.Fair) (trace : Trace target s)
    (k : Nat) (slots : List Nat) :
    ∃ count, ∀ i ∈ slots, activeAt (trace.atRound k).pool i →
      ∃ offset, offset < count ∧ i ∈ trace.schedule (k + offset) := by
  classical
  induction slots with
  | nil => exact ⟨0, by simp⟩
  | cons i is ih =>
    obtain ⟨count, covered⟩ := ih
    by_cases active : activeAt (trace.atRound k).pool i
    · obtain ⟨offset, selected⟩ := eventually_slot programs fair trace k i active
      refine ⟨max (offset + 1) count, ?_⟩
      intro j member activeJ
      rcases List.mem_cons.mp member with rfl | memTail
      · exact ⟨offset, by omega, selected⟩
      · obtain ⟨n, bound, seen⟩ := covered j memTail activeJ
        exact ⟨n, by omega, seen⟩
    · refine ⟨count, ?_⟩
      intro j member activeJ
      rcases List.mem_cons.mp member with rfl | memTail
      · exact (active activeJ).elim
      · exact covered j memTail activeJ

private theorem window_steps {m : Model} {t s : Pool} {target : Run m.targetProgram t} (trace : Trace target s)
    (k count : Nat) :
    Finite.Steps m.sourceProgram (trace.atRound k).pool (roundSchedule trace.schedule k count)
      (trace.atRound (k + count)).pool ∧
    MatchesSchedule (roundSchedule target.schedule k count) (roundSchedule trace.schedule k count) := by
  induction count generalizing k with
  | zero => exact ⟨.refl, .nil⟩
  | succ n ih =>
    obtain ⟨steps, aligned⟩ := ih (k + 1)
    have eq : k + 1 + n = k + (n + 1) := by omega
    exact ⟨eq ▸ Finite.append (trace.steps k) steps, append_alignment (trace.aligned k) aligned⟩

private theorem cover_window {m : Model} {t s : Pool} {target : Run m.targetProgram t}
    (programs : RelatedPrograms m) (fair : target.Fair) (trace : Trace target s) (k : Nat) :
    ∃ count, count ≠ 0 ∧ roundSchedule trace.schedule k count ≠ [] ∧
      Covers (trace.atRound k).pool (roundSchedule trace.schedule k count) := by
  obtain ⟨bound, covered⟩ := slots_bound programs fair trace k (List.range (trace.atRound k).pool.threads.length)
  obtain ⟨offset, moves⟩ := eventually_progress trace k
  let count := max (offset + 1) bound
  refine ⟨count, by dsimp [count]; omega, ?_, ?_⟩
  · obtain ⟨i, selected⟩ := List.exists_mem_of_ne_nil _ moves
    have inWindow := mem_window (count := count) (by dsimp [count]; omega) selected
    intro empty
    rw [empty] at inWindow
    cases inWindow
  · intro i active
    obtain ⟨n, within, selected⟩ :=
      covered i (List.mem_range.mpr (slot_bound active.choose_spec)) active
    exact mem_window (by dsimp [count]; omega) selected

theorem match_rounds {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, ∃ footprints : Nat → List Footprint,
        index 0 = 0 ∧
        (∀ n, Policy m (footprints n) ∧ Finite.Related m (footprints n) (target.pool (index n)) (source.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  obtain ⟨trace⟩ := trace_exists programs policy related safe target
  let window (k : Nat) := cover_window programs fair trace k
  let count (k : Nat) := (window k).choose
  let index : Nat → Nat := Nat.rec 0 fun _ k => k + count k
  let source : Run m.sourceProgram s :=
    ⟨fun n => (trace.atRound (index n)).pool, fun n => roundSchedule trace.schedule (index n) (count (index n)),
      trace.start, fun n => (window_steps trace (index n) (count (index n))).1,
      fun n => (window (index n)).choose_spec.2.1⟩
  refine ⟨source, (fun n => (window (index n)).choose_spec.2.2), index,
    (fun n => (trace.atRound (index n)).fs), rfl, ?_, ?_⟩
  · intro n
    exact ⟨(trace.atRound (index n)).policy, (trace.atRound (index n)).related⟩
  · intro n
    exact ⟨count (index n), (window (index n)).choose_spec.1, rfl,
      (window_steps trace (index n) (count (index n))).2⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair
