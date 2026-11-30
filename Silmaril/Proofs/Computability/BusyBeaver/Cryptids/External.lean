module

public import Silmaril.Computability.BusyBeaver.Cryptids.External.Defs
public import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.External.Proofs

theorem beep_shift {markedMax companionMax : Nat}
    (marked : Beeper markedMax) (companion : Beeper companionMax)
    (f : Fin (companionMax + 1) → Fin (markedMax + 1))
    (checked : checkQuotient marked companion f = true) (n : Nat) :
    marked.beepAt (n + 1) = companion.beepAt (n + 2) := by
  cases hm : marked.signal with
  | exit _ => simp [checkQuotient, hm] at checked
  | transition eventState eventRead =>
    cases hc : companion.signal with
    | transition _ _ => simp [checkQuotient, hm, hc] at checked
    | exit exitState =>
      simp only [checkQuotient, hm, hc, Bool.and_eq_true, beq_iff_eq] at checked
      rcases checked with ⟨⟨f_zero, _⟩, rows⟩
      let C := companion.table.toMachine
      let M := marked.table.toMachine
      have cell (q : Fin (companionMax + 1)) (a : Fin 2) :
          ∃ ci mi, C.transition q a = some ci ∧ M.transition (f q) a = some mi ∧
            ci.write = mi.write ∧ ci.move = mi.move ∧ f ci.target = mi.target ∧
            (ci.target == exitState) = (f q == eventState && a == eventRead) := by
        have h := List.all_eq_true.mp
          (List.all_eq_true.mp rows q (List.mem_finRange q)) a (List.mem_finRange a)
        change (match C.transition q a, M.transition (f q) a with
          | some ci, some mi =>
            ci.write == mi.write && decide (ci.move = mi.move) && f ci.target == mi.target &&
              (ci.target == exitState) == (f q == eventState && a == eventRead)
          | _, _ => false) = true at h
        cases ch : C.transition q a with
        | none => simp [ch] at h
        | some ci =>
          cases mh : M.transition (f q) a with
          | none => simp [ch, mh] at h
          | some mi =>
            simp only [ch, mh, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact ⟨ci, mi, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
      let project (c : Config (Fin (companionMax + 1)) (Fin 2)) :
          Config (Fin (markedMax + 1)) (Fin 2) := ⟨f c.state, c.head, c.tape⟩
      have step (c : Config (Fin (companionMax + 1)) (Fin 2)) :
          (C.step c).map project = M.step (project c) := by
        obtain ⟨ci, mi, ch, mh, write, move, target, _⟩ := cell c.state c.tape.head
        simp only [Machine.step, project, ch, mh, Option.map_some]
        rw [write, move, target]
      have run (t : Nat) :
          (C.runFrom t Machine.initial).map project = M.runFrom t Machine.initial := by
        induction t with
        | zero =>
          simp only [Machine.runFrom_zero, Option.map_some, project, Machine.initial]
          change some (⟨f 0, 0, default⟩ : Config _ (Fin 2)) = some ⟨0, 0, default⟩
          rw [f_zero]
        | succ t ih =>
          rw [Machine.runFrom_succ_last, Machine.runFrom_succ_last, ← ih]
          cases C.runFrom t Machine.initial with
          | none => rfl
          | some c => exact step c
      simp only [Beeper.beepAt, hm, hc, beepOnCell, BeepingMachine.beepAt,
        BeepingMachine.beepAtFrom]
      change (M.runFrom n Machine.initial).any (fun c =>
        c.state == eventState && c.tape.head == eventRead && (M.step c).isSome) =
        (C.runFrom (n + 1) Machine.initial).any (fun c => decide (c.state = exitState))
      rw [← run, Machine.runFrom_succ_last]
      cases C.runFrom n Machine.initial with
      | none => rfl
      | some c =>
        obtain ⟨ci, mi, ch, mh, _, _, _, event⟩ := cell c.state c.tape.head
        simp [Machine.step, project, ch, mh]
        simpa only [beq_iff_eq, beq_eq_decide] using event.symm

end Silmaril.Computability.BusyBeaver.Cryptids.External.Proofs
