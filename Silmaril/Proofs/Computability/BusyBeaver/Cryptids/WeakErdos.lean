module

public import Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos.Defs
import Silmaril.Computability.BusyBeaver.Beeping.Thms
import Silmaril.Computability.BusyBeaver.Thms
import Mathlib.Tactic.FinCases
import all Silmaril.Computability.BusyBeaver.Cryptids.Defs
import all Silmaril.Computability.BusyBeaver.Notation
import all Init.Data.String.Legacy

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos.Proofs

set_option maxRecDepth 4000 in
theorem marked_program : weakErdos44.program = .ok ⟨3, 3, marked⟩ := by cbv

set_option maxRecDepth 4000 in
theorem companion_program : weakErdos54.program = .ok ⟨4, 3, companion.machine⟩ := by cbv

private theorem marked_cell (q a : Fin 4) :
    ∃ i, marked.transition q a = some i ∧
      (i.write ≠ 0 ↔ a ≠ 0 ∨ q = 0) ∧
      (i.move = .left → 2 ≤ i.target.val ∧ (q.val < 2 ∨ a ≠ 0)) ∧
      (i.move = .right → i.target.val < 2 ∧ (q = 0 ∨ 2 ≤ q.val ∨ a ≠ 0)) := by
  fin_cases q <;> fin_cases a <;> exact ⟨_, rfl, by decide⟩

/-- The nonblank interval is [0, edge). A/B cannot be to its left, and
C/D cannot be at or beyond its right endpoint. -/
private def TapeInvariant (c : Config (Fin 4) (Fin 4)) : Prop :=
  ∃ edge : Int, 0 ≤ edge ∧ -1 ≤ c.head ∧ c.head ≤ edge ∧
    (c.state.val < 2 → 0 ≤ c.head) ∧ (2 ≤ c.state.val → c.head < edge) ∧
    ∀ x : Int, c.tape.nth (x - c.head) ≠ 0 ↔ 0 ≤ x ∧ x < edge

private theorem initial_invariant : TapeInvariant (Machine.initial : Config (Fin 4) (Fin 4)) := by
  refine ⟨0, by decide, by decide, by decide, fun _ => by decide, fun h => ?_, fun x => ?_⟩
  · exact (by decide : ¬ 2 ≤ (0 : Fin 4).val) h |>.elim
  · have blank (i : Int) : (default : Turing.Tape (Fin 4)).nth i = 0 := by
      cases i with
      | ofNat n => cases n <;> rfl
      | negSucc _ => rfl
    change (default : Turing.Tape (Fin 4)).nth (x - 0) ≠ 0 ↔ 0 ≤ x ∧ x < 0
    rw [blank]
    omega

private theorem step_invariant (c : Config (Fin 4) (Fin 4)) (hc : TapeInvariant c) :
    ∃ next, marked.step c = some next ∧ TapeInvariant next := by
  obtain ⟨edge, edgeNonneg, lower, upper, rightFloor, leftCeiling, support⟩ := hc
  obtain ⟨i, cell, write, left, right⟩ := marked_cell c.state c.tape.head
  have read : c.tape.head ≠ 0 ↔ 0 ≤ c.head ∧ c.head < edge := by simpa using support c.head
  let grows : Prop := c.state = 0 ∧ c.tape.head = 0
  have : Decidable grows := instDecidableAnd
  let edge' := if grows then edge + 1 else edge
  have growthPosition (h : grows) : c.head = edge := by
    have hfloor := rightFloor (by rw [h.1]; decide)
    have hblank := h.2
    omega
  have edgeLe : edge ≤ edge' := by
    dsimp [edge']
    split <;> omega
  have afterWrite (x : Int) :
      (c.tape.write i.write).nth (x - c.head) ≠ 0 ↔ 0 ≤ x ∧ x < edge' := by
    rw [Turing.Tape.write_nth]
    by_cases atHead : x = c.head
    · subst x
      simp only [sub_self, ite_eq_left, write]
      by_cases hg : grows
      · have atEdge := growthPosition hg
        simp [edge', hg, hg.1]
        omega
      · have nonGrowth : c.tape.head ≠ 0 ∨ c.state = 0 ↔ c.tape.head ≠ 0 := by
          by_cases ha : c.tape.head = 0 <;> simp_all [grows]
        rw [nonGrowth, read]
        simp [edge', hg]
    · rw [ite_eq_right (by omega), support]
      by_cases hg : grows
      · have atEdge := growthPosition hg
        simp only [edge', ite_eq_left hg]
        omega
      · simp [edge', hg]
  simp only [Machine.step, cell, Option.map_some]
  cases direction : i.move with
  | left =>
    obtain ⟨target, source⟩ := left direction
    have floor : 0 ≤ c.head := source.elim rightFloor (fun h => (read.mp h).1)
    refine ⟨_, rfl, edge', by omega, by simpa using (show -1 ≤ c.head - 1 by omega),
      by simpa using (show c.head - 1 ≤ edge' by omega), ?_, ?_, ?_⟩
    · intro h
      change i.target.val < 2 at h
      omega
    · intro _
      change c.head - 1 < edge'
      omega
    · intro x
      change ((c.tape.write i.write).move .left).nth (x - (c.head - 1)) ≠ 0 ↔ _
      rw [Turing.Tape.move_left_nth, show x - (c.head - 1) - 1 = x - c.head by omega]
      exact afterWrite x
  | right =>
    obtain ⟨target, source⟩ := right direction
    have headLt : c.head < edge' := by
      rcases source with ha | hCD | hread
      · by_cases hb : c.tape.head = 0
        · simp [edge', grows, ha, hb]
          omega
        · exact lt_of_lt_of_le (read.mp hb).2 edgeLe
      · exact lt_of_lt_of_le (leftCeiling hCD) edgeLe
      · exact lt_of_lt_of_le (read.mp hread).2 edgeLe
    refine ⟨_, rfl, edge', by omega, by simpa using (show -1 ≤ c.head + 1 by omega),
      by simpa using (show c.head + 1 ≤ edge' by omega), ?_, ?_, ?_⟩
    · intro _
      change 0 ≤ c.head + 1
      omega
    · intro h
      change 2 ≤ i.target.val at h
      omega
    · intro x
      change ((c.tape.write i.write).move .right).nth (x - (c.head + 1)) ≠ 0 ↔ _
      rw [Turing.Tape.move_right_nth, show x - (c.head + 1) + 1 = x - c.head by omega]
      exact afterWrite x

private theorem run_invariant (n : Nat) :
    ∃ c, marked.runFrom n Machine.initial = some c ∧ TapeInvariant c := by
  induction n with
  | zero => exact ⟨_, rfl, initial_invariant⟩
  | succ n ih =>
    obtain ⟨c, run, invariant⟩ := ih
    obtain ⟨next, step, nextInvariant⟩ := step_invariant c invariant
    exact ⟨next, by rw [Machine.runFrom_succ_last, run]; exact step, nextInvariant⟩

private theorem isMarked_iff (c : Config (Fin 4) (Fin 4)) :
    isMarked c = true ↔ c.state = 2 ∧ c.tape.head = 0 := by
  simp [isMarked]

theorem adjacent_blank {n : Nat} {c : Config (Fin 4) (Fin 4)}
    (run : marked.runFrom n Machine.initial = some c) (event : isMarked c = true) :
    c.tape.nth (-1) = 0 := by
  obtain ⟨c', run', invariant⟩ := run_invariant n
  rw [run, Option.some.injEq] at run'
  subst c'
  obtain ⟨state, blank⟩ := (isMarked_iff c).mp event
  obtain ⟨edge, _, _, _, _, ceiling, support⟩ := invariant
  have below := ceiling (by rw [state]; decide)
  have read : c.tape.head ≠ 0 ↔ 0 ≤ c.head ∧ c.head < edge := by simpa using support c.head
  have headNeg : c.head < 0 := by omega
  by_contra nonblank
  have offset : c.head - 1 - c.head = -1 := by omega
  have occupied := (support (c.head - 1)).mp (by rwa [offset])
  omega

private theorem ordinary_cell (q a : Fin 4) (h : ¬ (q = 2 ∧ a = 0)) :
    companion.machine.transition (embedState q) a =
      (marked.transition q a).map fun i => ⟨i.write, i.move, embedState i.target⟩ := by
  fin_cases q <;> fin_cases a <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

theorem ordinary_step (c : Config (Fin 4) (Fin 4)) (quiet : isMarked c = false) :
    companion.machine.step (embed c) = (marked.step c).map embed := by
  have h : ¬ (c.state = 2 ∧ c.tape.head = 0) := by simpa [isMarked] using quiet
  simp only [Machine.step, embed, ordinary_cell _ _ h]
  cases marked.transition c.state c.tape.head <;> rfl

theorem detour (c : Config (Fin 4) (Fin 4)) (event : isMarked c = true)
    (leftBlank : c.tape.nth (-1) = 0) :
    companion.machine.runFrom 1 (embed c) = some ⟨3, c.head - 1, c.tape.move .left⟩ ∧
    companion.machine.runFrom 2 (embed c) = some ⟨4, c.head, c.tape⟩ ∧
    companion.machine.runFrom 3 (embed c) = (marked.step c).map embed := by
  obtain ⟨state, blank⟩ := (isMarked_iff c).mp event
  have movedBlank : (c.tape.move .left).head = 0 := by
    rw [← Turing.Tape.nth_zero, Turing.Tape.move_left_nth]
    exact leftBlank
  have noWrite : c.tape.write 0 = c.tape := by rw [← blank, Turing.Tape.write_self]
  have noWriteLeft : (c.tape.move .left).write 0 = c.tape.move .left := by
    rw [← movedBlank, Turing.Tape.write_self]
  have enterCell : companion.machine.transition (embedState 2) 0 = some ⟨0, .left, 3⟩ := rfl
  have exitCell : companion.machine.transition 3 0 = some ⟨0, .right, 4⟩ := rfl
  have returnCell : companion.machine.transition 4 0 = some ⟨0, .right, 1⟩ := rfl
  have markCell : marked.transition 2 0 = some ⟨0, .right, 1⟩ := rfl
  have enter : companion.machine.runFrom 1 (embed c) =
      some ⟨3, c.head - 1, c.tape.move .left⟩ := by
    rw [Machine.runFrom_succ_last, Machine.runFrom_zero]
    simp [Machine.step, embed, state, blank, enterCell, noWrite]
  have exit : companion.machine.runFrom 2 (embed c) = some ⟨4, c.head, c.tape⟩ := by
    rw [Machine.runFrom_succ_last, enter]
    simp [Machine.step, movedBlank, exitCell, noWriteLeft]
  refine ⟨enter, exit, ?_⟩
  rw [Machine.runFrom_succ_last, exit]
  simp [Machine.step, state, blank, returnCell, markCell, embed, embedState]

private theorem marked_beep_of_run {n : Nat} {c : Config (Fin 4) (Fin 4)}
    (run : marked.runFrom n Machine.initial = some c) :
    markedBeep (n + 1) = isMarked c := by
  obtain ⟨i, cell, _⟩ := marked_cell c.state c.tape.head
  simp [markedBeep, beepOnCell, run, isMarked, Machine.step, cell]

theorem run_at_companionTime (n : Nat) :
    companion.machine.runFrom (companionTime n) Machine.initial =
      (marked.runFrom n Machine.initial).map embed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c, run, _⟩ := run_invariant n
    rw [companionTime, marked_beep_of_run run, Machine.runFrom_add, ih, run,
      Machine.runFrom_succ_last, run]
    change companion.machine.runFrom (if isMarked c then 3 else 1) (embed c) = _
    cases event : isMarked c
    · simp only [Bool.false_eq_true, ite_false, Machine.runFrom_succ_last, Machine.runFrom_zero,
        Option.bind_some]
      exact ordinary_step c event
    · simpa only [ite_true, Option.bind_some] using (detour c event (adjacent_blank run event)).2.2

theorem companionTime_bounds (n : Nat) :
    n ≤ companionTime n ∧ companionTime n ≤ 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [companionTime]
    split <;> omega

private theorem companion_beep_of_run {n : Nat} {c : Config (Fin 5) (Fin 4)}
    (run : companion.machine.runFrom n Machine.initial = some c) :
    companion.beepAt (n + 1) = decide (c.state = 3) := by
  rw [BeepingMachine.beepAt, BeepingMachine.beepAtFrom, run]
  rfl

private theorem embedState_ne_D (q : Fin 4) : embedState q ≠ 3 := by
  fin_cases q <;> decide

private theorem beep_in_block (n k : Nat) (positive : 0 < k)
    (within : companionTime n + k ≤ companionTime (n + 1)) :
    companion.beepAt (companionTime n + k) = (markedBeep (n + 1) && k == 2) := by
  obtain ⟨c, run, _⟩ := run_invariant n
  have sync : companion.machine.runFrom (companionTime n) Machine.initial = some (embed c) := by
    rw [run_at_companionTime, run]
    rfl
  have firstQuiet : companion.beepAt (companionTime n + 1) = false := by
    rw [companion_beep_of_run sync, decide_eq_false_iff_not]
    exact embedState_ne_D c.state
  have length : k ≤ (if markedBeep (n + 1) then 3 else 1) := by
    rw [companionTime] at within
    omega
  by_cases event : markedBeep (n + 1) = true
  · simp only [event, ite_true] at length
    have mark : isMarked c = true := (marked_beep_of_run run).symm.trans event
    obtain ⟨enter, exit, _⟩ := detour c mark (adjacent_blank run mark)
    have lands {j : Nat} {next : Config (Fin 5) (Fin 4)}
        (localRun : companion.machine.runFrom j (embed c) = some next) :
        companion.machine.runFrom (companionTime n + j) Machine.initial = some next := by
      rw [Machine.runFrom_add, sync]
      exact localRun
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · simpa [event] using firstQuiet
    · exact companion_beep_of_run (lands enter) |>.trans (by simp [event])
    · exact companion_beep_of_run (lands exit) |>.trans (by simp [event])
  · simp only [ite_eq_right event] at length
    obtain rfl : k = 1 := by omega
    simpa using firstQuiet

private theorem block_cover {t : Nat} (ht : 0 < t) :
    ∃ n, companionTime n < t ∧ t ≤ companionTime (n + 1) := by
  have covered (m : Nat) (hle : t ≤ companionTime m) :
      ∃ n, companionTime n < t ∧ t ≤ companionTime (n + 1) := by
    induction m with
    | zero => exact (Nat.not_lt_zero _ (lt_of_lt_of_le ht hle)).elim
    | succ m ih =>
      by_cases h : t ≤ companionTime m
      · exact ih h
      · exact ⟨m, by omega, hle⟩
  exact covered t (companionTime_bounds t).1

theorem beep_iff (t : Nat) :
    companion.beepAt t = true ↔
      ∃ n, markedBeep (n + 1) = true ∧ t = companionTime n + 2 := by
  constructor
  · intro beep
    have ht : 0 < t := by
      cases t with
      | zero => simp at beep
      | succ n => exact Nat.zero_lt_succ n
    obtain ⟨n, lower, upper⟩ := block_cover ht
    obtain ⟨k, rfl⟩ : ∃ k, t = companionTime n + k := ⟨t - companionTime n, by omega⟩
    rw [beep_in_block n k (by omega) upper, Bool.and_eq_true, beq_iff_eq] at beep
    exact ⟨n, beep.1, congrArg (companionTime n + ·) beep.2⟩
  · rintro ⟨n, beep, rfl⟩
    rw [beep_in_block n 2 (by decide) (by simp [companionTime, beep])]
    simp [beep]

theorem infinitelyOften_iff :
    (∀ cutoff, ∃ t > cutoff, markedBeep t = true) ↔ companion.InfinitelyOften := by
  constructor
  · intro late cutoff
    obtain ⟨t, later, beep⟩ := late cutoff
    cases t with
    | zero => omega
    | succ n =>
      have bound := (companionTime_bounds n).1
      exact ⟨companionTime n + 2, by omega, (beep_iff _).2 ⟨n, beep, rfl⟩⟩
  · intro late cutoff
    obtain ⟨t, later, beep⟩ := late (3 * cutoff)
    obtain ⟨n, mark, rfl⟩ := (beep_iff t).1 beep
    have bound := (companionTime_bounds n).2
    exact ⟨n + 1, by omega, mark⟩

theorem eventuallySilent_iff :
    (∃ cutoff, ∀ t > cutoff, markedBeep t = false) ↔ companion.EventuallySilent := by
  constructor
  · rintro ⟨cutoff, quiet⟩
    refine ⟨3 * cutoff, fun t later => ?_⟩
    cases beep : companion.beepAt t with
    | false => rfl
    | true =>
      obtain ⟨n, mark, rfl⟩ := (beep_iff t).1 beep
      have bound := (companionTime_bounds n).2
      rw [quiet (n + 1) (by omega)] at mark
      contradiction
  · rintro ⟨cutoff, quiet⟩
    refine ⟨cutoff, fun t later => ?_⟩
    cases t with
    | zero => rfl
    | succ n =>
      cases beep : markedBeep (n + 1) with
      | false => rfl
      | true =>
        have bound := (companionTime_bounds n).1
        have observed := (beep_iff _).2 ⟨n, beep, rfl⟩
        rw [quiet (companionTime n + 2) (by omega)] at observed
        contradiction

end Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos.Proofs
