module

public import Silmaril.Computability.BusyBeaver.Collatz17.Defs
import Silmaril.Computability.BusyBeaver.Thms
import all Silmaril.Computability.BusyBeaver.Notation
import all Init.Data.List.SplitOn.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Basic
import Mathlib.Tactic.FinCases
import all Mathlib.Computability.TuringMachine.Tape
import Mathlib.Tactic.SplitIfs

namespace Silmaril.Computability.BusyBeaver.Collatz17.Proofs

open Turing

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

public theorem exactBeeper : Cryptids.collatzBeeper = some ⟨program, beeper⟩ := by
  have dims : Cryptids.collatz17.program.toOption.map (fun p => (p.maxState, p.maxSymbol)) =
      some (16, 1) := by cbv
  cases hp : Cryptids.collatz17.program.toOption with
  | none => simp [hp] at dims
  | some p =>
    rcases p with ⟨states, symbols, machine⟩
    simp [hp] at dims
    obtain ⟨rfl, rfl⟩ := dims
    simp [program, beeper, Cryptids.collatzBeeper, Cryptids.Literal.beeper, hp]

public theorem blank : C 1 1 1 Machine.initial := by
  refine ⟨rfl, rfl, fun p => ?_⟩
  have hz : cell (Machine.initial : Cfg) p = 0 := by
    cases p with
    | ofNat i => cases i <;> rfl
    | negSucc i => rfl
  rw [hz, layout]
  split
  · simp_all
    omega
  · rfl

public theorem C.unique {n v K : Nat} {c d : Cfg} (hc : C n v K c) (hd : C n v K d) :
    c = d := by
  have hstate := hc.1.trans hd.1.symm
  have hhead := hc.2.1.trans hd.2.1.symm
  have hcell (i : Int) : c.tape.nth i = d.tape.nth i := by
    simpa [cell, hc.2.1, hd.2.1] using (hc.2.2 i).trans (hd.2.2 i).symm
  have ht : c.tape = d.tape := by
    have center : c.tape.head = d.tape.head := hcell 0
    have left : c.tape.left = d.tape.left := ListBlank.ext (fun i => hcell (.negSucc i))
    have right : c.tape.right = d.tape.right := ListBlank.ext (fun i => hcell (.ofNat (i + 1)))
    cases hcTape : c.tape
    cases hdTape : d.tape
    simp only [hcTape, hdTape] at center left right
    congr
  cases c; cases d
  congr

private theorem beep_shift {c d : Cfg} (h : beeper.machine.step c = some d) (t : Nat) :
    beeper.beepAtFrom c (t + 2) = beeper.beepAtFrom d (t + 1) := by
  simp only [BeepingMachine.beepAtFrom, beeper.machine.runFrom_succ t, h, Option.bind_some]

private theorem count_step {c d : Cfg} (h : beeper.machine.step c = some d) (t : Nat) :
    beepCountFrom c (t + 1) =
      (decide (c.state = (14 : Fin 17))).toNat + beepCountFrom d t := by
  induction t with
  | zero =>
    change (decide (c.state = (14 : Fin 17))).toNat + 0 = _
    rfl
  | succ t ih =>
    rw [beepCountFrom, beep_shift h, ih]
    rw [beepCountFrom]
    omega

private inductive Walk : Cfg → Nat → Nat → Cfg → Prop
  | nil (c : Cfg) : Walk c 0 0 c
  | cons {c d e : Cfg} {t count : Nat} (step : beeper.machine.step c = some d) (nonA : c.state ≠ 0)
      (rest : Walk d t count e) :
      Walk c (t + 1) ((decide (c.state = (14 : Fin 17))).toNat + count) e

private theorem Walk.trans {c d e : Cfg} {i j p q : Nat}
    (h : Walk c i p d) (k : Walk d j q e) : Walk c (i + j) (p + q) e := by
  induction h with
  | nil => simpa using k
  | @cons a b _ t count step nonA rest ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact Walk.cons step nonA (ih k)

private theorem Walk.run {c d : Cfg} {t count : Nat} (h : Walk c t count d) :
    beeper.machine.runFrom t c = some d := by
  induction h with
  | nil => rfl
  | cons hs _ _ ih => rw [beeper.machine.runFrom_succ, hs]; exact ih

private theorem Walk.noA {c d : Cfg} {t count : Nat} (h : Walk c t count d) :
    ∀ i < t, ∀ e, beeper.machine.runFrom i c = some e → e.state ≠ 0 := by
  induction h with
  | nil => omega
  | cons hs hn _ ih =>
    intro i hi e he
    cases i with
    | zero =>
      change some _ = some e at he
      exact (Option.some.inj he) ▸ hn
    | succ i =>
      rw [beeper.machine.runFrom_succ, hs] at he
      exact ih i (by omega) e he

private theorem Walk.count {c d : Cfg} {t count : Nat} (h : Walk c t count d) :
    beepCountFrom c t = count := by
  induction h with
  | nil => rfl
  | cons hs _ _ ih => rw [count_step hs, ih]

private theorem Walk.firstReturn {c d e : Cfg} {t count : Nat} (ha : c.state = 0)
    (hs : beeper.machine.step c = some d) (hw : Walk d t count e) (he : e.state = 0) :
    FirstReturn c (t + 1) count e := by
  refine ⟨by omega, ?_, he, ?_, ?_⟩
  · rw [beeper.machine.runFrom_succ, hs]; exact hw.run
  · rintro (_ | i) hi ht next hr
    · omega
    · rw [beeper.machine.runFrom_succ, hs] at hr
      exact hw.noA i (by omega) next hr
  · rw [count_step hs, ha, hw.count]; exact Nat.zero_add _

/-- State, head position and the entire absolute tape at a proof checkpoint. -/
private def At (q : Fin 17) (x : Int) (f : Int → Fin 2) (c : Cfg) : Prop :=
  c.state = q ∧ c.head = x ∧ ∀ p, cell c p = f p

private theorem At.rehead {q : Fin 17} {x y : Int} {f : Int → Fin 2} {c : Cfg}
    (h : At q x f c) (eq : x = y) : At q y f c := eq ▸ h

private def moveHead (dir : Dir) (x : Int) : Int :=
  match dir with | .left => x - 1 | .right => x + 1

private def advance (c : Cfg) (w : Fin 2) (dir : Dir) (q : Fin 17) : Cfg :=
  ⟨q, moveHead dir c.head,
    (c.tape.write w).move dir⟩

private theorem read_advance (c : Cfg) (w : Fin 2) (dir : Dir) (q : Fin 17) (p : Int) :
    cell (advance c w dir q) p = if p = c.head then w else cell c p := by
  cases dir with
  | left =>
    simp only [cell, advance, moveHead, Tape.move_left_nth]
    rw [show p - (c.head - 1) - 1 = p - c.head by omega, Tape.write_nth]
    simp only [Int.sub_eq_zero]
  | right =>
    simp only [cell, advance, moveHead, Tape.move_right_nth]
    rw [show p - (c.head + 1) + 1 = p - c.head by omega, Tape.write_nth]
    simp only [Int.sub_eq_zero]

private theorem stepAt {q q' : Fin 17} {x : Int} {f g : Int → Fin 2} {c : Cfg}
    (hc : At q x f c) {r w : Fin 2} {dir : Dir} (read : f x = r)
    (instr : beeper.machine.transition q r = some ⟨w, dir, q'⟩)
    (tape : ∀ p, (if p = x then w else f p) = g p) :
    ∃ d, beeper.machine.step c = some d ∧
      At q' (moveHead dir x) g d := by
  have hr : c.tape.head = r := by simpa [cell, hc.2.1] using (hc.2.2 x).trans read
  refine ⟨advance c w dir q', ?_, rfl, ?_, fun p => ?_⟩
  · rw [Machine.step, hc.1, hr, instr]; rfl
  · cases dir <;> simp [advance, hc.2.1]
  · rw [read_advance, hc.2.1, hc.2.2]; exact tape p

private theorem walkStep {q q' : Fin 17} {x : Int} {f g : Int → Fin 2} {c : Cfg}
    (hc : At q x f c) (nonA : q ≠ 0) {r w : Fin 2} {dir : Dir} (read : f x = r)
    (instr : beeper.machine.transition q r = some ⟨w, dir, q'⟩)
    (tape : ∀ p, (if p = x then w else f p) = g p) :
    ∃ d, Walk c 1 (decide (q = (14 : Fin 17))).toNat d ∧
      At q' (moveHead dir x) g d := by
  obtain ⟨d, hs, hd⟩ := stepAt hc read instr tape
  refine ⟨d, ?_, hd⟩
  simpa only [hc.1, Nat.add_zero] using Walk.cons hs (hc.1.symm ▸ nonA) (Walk.nil d)

private theorem sweepRight {q : Fin 17} {x : Int} {f : Int → Fin 2} {c : Cfg} {length : Nat}
    (hc : At q x f c) (nonA : q ≠ 0) (quiet : q ≠ 14)
    (instr : beeper.machine.transition q 1 = some ⟨1, .right, q⟩)
    (ones : ∀ p, x ≤ p → p < x + length → f p = 1) :
    ∃ d, Walk c length 0 d ∧ At q (x + length) f d := by
  induction length generalizing x c with
  | zero => exact ⟨c, Walk.nil c, by simpa using hc⟩
  | succ l ih =>
    have hx := ones x (by omega) (by omega)
    obtain ⟨d, hcd, hd⟩ := walkStep (g := f) hc nonA hx instr
      (fun p => by by_cases hp : p = x <;> simp [hp, hx])
    obtain ⟨e, hde, he⟩ := ih hd (fun p hp hq => by simp only [moveHead] at hp hq; exact ones p (by omega) (by omega))
    refine ⟨e, ?_, ?_⟩
    · simpa [quiet, Nat.add_comm] using hcd.trans hde
    · exact he.rehead (by simp only [moveHead]; omega)

private theorem sweepLeft {q : Fin 17} {x : Int} {f : Int → Fin 2} {c : Cfg} {length : Nat}
    (hc : At q x f c) (nonA : q ≠ 0) (quiet : q ≠ 14)
    (instr : beeper.machine.transition q 1 = some ⟨1, .left, q⟩)
    (ones : ∀ p, x - length < p → p ≤ x → f p = 1) :
    ∃ d, Walk c length 0 d ∧ At q (x - length) f d := by
  induction length generalizing x c with
  | zero => exact ⟨c, Walk.nil c, by simpa using hc⟩
  | succ l ih =>
    have hx := ones x (by omega) (by omega)
    obtain ⟨d, hcd, hd⟩ := walkStep (g := f) hc nonA hx instr
      (fun p => by by_cases hp : p = x <;> simp [hp, hx])
    obtain ⟨e, hde, he⟩ := ih hd (fun p hp hq => by simp only [moveHead] at hp hq; exact ones p (by omega) (by omega))
    refine ⟨e, ?_, ?_⟩
    · simpa [quiet, Nat.add_comm] using hcd.trans hde
    · exact he.rehead (by simp only [moveHead]; omega)

private theorem rightTo {q : Fin 17} {x y : Int} {f : Int → Fin 2} {c : Cfg}
    (hc : At q x f c) (hxy : x ≤ y) (nonA : q ≠ 0) (quiet : q ≠ 14)
    (instr : beeper.machine.transition q 1 = some ⟨1, .right, q⟩)
    (ones : ∀ p, x ≤ p → p < y → f p = 1) :
    ∃ d t, Walk c t 0 d ∧ At q y f d := by
  have he : x + ((y - x).toNat : Int) = y := by omega
  obtain ⟨d, h, hd⟩ := sweepRight (length := (y - x).toNat) hc nonA quiet instr
    (fun p hp hq => ones p hp (he ▸ hq))
  exact ⟨d, _, h, he ▸ hd⟩

private theorem leftTo {q : Fin 17} {x y : Int} {f : Int → Fin 2} {c : Cfg}
    (hc : At q x f c) (hyx : y ≤ x) (nonA : q ≠ 0) (quiet : q ≠ 14)
    (instr : beeper.machine.transition q 1 = some ⟨1, .left, q⟩)
    (ones : ∀ p, y < p → p ≤ x → f p = 1) :
    ∃ d t, Walk c t 0 d ∧ At q y f d := by
  have he : x - ((x - y).toNat : Int) = y := by omega
  obtain ⟨d, h, hd⟩ := sweepLeft (length := (x - y).toNat) hc nonA quiet instr
    (fun p hp hq => ones p (he ▸ hp) hq)
  exact ⟨d, _, h, he ▸ hd⟩

local macro "head_arith" : tactic =>
  `(tactic| (first | (simp only [moveHead] at * <;> omega) | omega))

local macro "cells" : tactic =>
  `(tactic| (simp only [layout, moveHead, List.mem_cons, List.mem_nil_iff, or_false, lt_max_iff,
    true_or, or_true, not_true_eq_false, not_false_eq_true, and_true, and_false] at *
    <;> (first | (split_ifs <;> first | rfl | omega) | rfl | omega)))

private theorem int_max (a b : Nat) : ((max a b : Nat) : Int) = max (a : Int) (b : Int) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (show (a : Int) ≤ b by omega)]
  · rw [max_eq_left h, max_eq_left (show (b : Int) ≤ a by omega)]

/-- The decoded rows used by the proof. `transition_rows` checks the entire matrix. -/
private def rows : Vector (Vector (Option (Instruction (Fin 17) (Fin 2))) 2) 17 :=
  #v[
    #v[some ⟨1, .right, 11⟩, some ⟨0, .right, 1⟩],
    #v[some ⟨1, .left, 2⟩, some ⟨1, .right, 1⟩],
    #v[some ⟨0, .left, 10⟩, some ⟨0, .left, 3⟩],
    #v[some ⟨1, .right, 4⟩, some ⟨1, .left, 3⟩],
    #v[some ⟨0, .right, 5⟩, some ⟨0, .right, 1⟩],
    #v[some ⟨0, .left, 6⟩, some ⟨0, .left, 6⟩],
    #v[some ⟨1, .left, 7⟩, some ⟨1, .left, 6⟩],
    #v[some ⟨0, .right, 0⟩, some ⟨0, .right, 8⟩],
    #v[some ⟨1, .right, 9⟩, some ⟨1, .right, 8⟩],
    #v[some ⟨1, .right, 5⟩, some ⟨1, .right, 5⟩],
    #v[some ⟨0, .right, 0⟩, some ⟨1, .left, 10⟩],
    #v[some ⟨0, .left, 12⟩, some ⟨0, .left, 12⟩],
    #v[some ⟨0, .left, 13⟩, some ⟨1, .left, 12⟩],
    #v[some ⟨1, .right, 14⟩, some ⟨1, .left, 13⟩],
    #v[some ⟨0, .right, 0⟩, some ⟨0, .right, 15⟩],
    #v[some ⟨0, .right, 16⟩, some ⟨1, .right, 15⟩],
    #v[some ⟨1, .right, 11⟩, some ⟨1, .right, 16⟩]]

private theorem transition_rows (q : Fin 17) (s : Fin 2) :
    beeper.machine.transition q s = ((rows.get q).get s) := by
  cbv

private theorem rowF (r : Fin 2) : beeper.machine.transition 5 r = some ⟨0, .left, 6⟩ := by
  fin_cases r <;> exact transition_rows _ _

private theorem rowJ (r : Fin 2) : beeper.machine.transition 9 r = some ⟨1, .right, 5⟩ := by
  fin_cases r <;> exact transition_rows _ _

private theorem rowL (r : Fin 2) : beeper.machine.transition 11 r = some ⟨0, .left, 12⟩ := by
  fin_cases r <;> exact transition_rows _ _

private theorem resetCopy {n K j h : Int} {c : Cfg}
    (hc : At 14 j (layout n (max K (h + 1)) [h]) c)
    (hleft : -n ≤ j) (hright : j < -1) (hh : 0 ≤ h) :
    ∃ d t, Walk c t 1 d ∧ At 14 (j + 1) (layout n (max K (h + 2)) [h + 1]) d := by
  obtain ⟨a, ca, ha⟩ := walkStep (g := layout n (max K (h + 1)) [j, h])
    hc (by decide) (r := 1) (by cells) (w := 0) (dir := .right) (q' := 15)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨b, _, ab, hb⟩ := rightTo (y := -1) ha (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨d, bd, hd⟩ := walkStep (g := layout n (max K (h + 1)) [j, h])
    hb (by decide) (r := 0) (by cells) (w := 0) (dir := .right) (q' := 16)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨e, _, de, he⟩ := rightTo (y := h) hd (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨f, ef, hf⟩ := walkStep (g := layout n (max K (h + 1)) [j])
    he (by decide) (r := 0) (by cells) (w := 1) (dir := .right) (q' := 11)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨g, fg, hg⟩ := walkStep (g := layout n (max K (h + 2)) [j, h + 1])
    hf (by decide) rfl (rowL _) (by intro p; cells)
  obtain ⟨i, _, gi, hi⟩ := leftTo (y := -1) hg (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨k, ik, hk⟩ := walkStep (g := layout n (max K (h + 2)) [j, h + 1])
    hi (by decide) (r := 0) (by cells) (w := 0) (dir := .left) (q' := 13)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨l, _, kl, hl⟩ := leftTo (y := j) hk (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨m, lm, hm⟩ := walkStep (g := layout n (max K (h + 2)) [h + 1])
    hl (by decide) (r := 0) (by cells) (w := 1) (dir := .right) (q' := 14)
      (transition_rows _ _) (by intro p; cells)
  exact ⟨m, _, ca.trans (ab.trans (bd.trans (de.trans (ef.trans (fg.trans
    (gi.trans (ik.trans (kl.trans lm)))))))), hm⟩

/-- The counter still has `remaining` old cells at or to the right of O. -/
private theorem resetTail {n K : Int} (remaining : Nat) {h : Int} {c : Cfg}
    (hc : At 14 (-1 - remaining) (layout n (max K (h + 1)) [h]) c)
    (hleft : -n ≤ -1 - (remaining : Int)) (hh : 0 ≤ h) :
    ∃ d t, Walk c t (remaining + 1) d ∧
      At 0 0 (layout n (max K (h + remaining + 1)) [h + remaining]) d := by
  induction remaining generalizing h c with
  | zero =>
    have hc' : At 14 (-1) (layout n (max K (h + 1)) [h]) c := by simpa using hc
    obtain ⟨d, cd, hd⟩ := walkStep (g := layout n (max K (h + 1)) [h])
      hc' (by decide) (r := 0) (by cells) (w := 0) (dir := .right) (q' := 0)
      (transition_rows _ _) (by intro p; cells)
    exact ⟨d, 1, cd, by simpa [moveHead] using hd⟩
  | succ r ih =>
    obtain ⟨d, t, cd, hd⟩ := resetCopy hc hleft (by head_arith) hh
    have hd' : At 14 (-1 - r) (layout n (max K ((h + 1) + 1)) [h + 1]) d := by
      convert hd using 2 <;> head_arith
    obtain ⟨e, u, de, he⟩ := ih hd' (by head_arith) (by head_arith)
    refine ⟨e, t + u, ?_, ?_⟩
    · simpa only [Nat.add_comm] using cd.trans de
    · convert he using 3 <;> head_arith

public theorem reset {n K : Nat} (hn : 0 < n) (hK : 0 < K) {c : Cfg} (hc : C n 1 K c) :
    ∃ d t, FirstReturn c t n d ∧ C (n + 1) (n + 1) (max K (n + 1)) d := by
  have ha : At 0 0 (layout n K [0]) c := hc
  obtain ⟨a, ca, ha⟩ := stepAt (g := layout n K []) ha
    (r := 0) (by cells) (w := 1) (dir := .right) (q' := 11) (transition_rows _ _) (by intro p; cells)
  obtain ⟨b, ab, hb⟩ := walkStep (g := layout n (max K 2) [1])
    ha (by decide) rfl (rowL _) (by intro p; cells)
  obtain ⟨d, _, bd, hd⟩ := leftTo (y := -1) hb (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨e, de, he⟩ := walkStep (g := layout n (max K 2) [1])
    hd (by decide) (r := 0) (by cells) (w := 0) (dir := .left) (q' := 13)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨f, _, ef, hf⟩ := leftTo (y := -(n : Int) - 1) he (by head_arith) (by decide) (by decide)
    (transition_rows _ _) (by intro p hp hq; cells)
  obtain ⟨g, fg, hg⟩ := walkStep (g := layout ((n : Int) + 1) (max K 2) [1])
    hf (by decide) (r := 0) (by cells) (w := 1) (dir := .right) (q' := 14)
      (transition_rows _ _) (by intro p; cells)
  have hg' : At 14 (-1 - ((n - 1 : Nat) : Int))
      (layout ((n : Int) + 1) (max K (1 + 1)) [1]) g := hg.rehead (by head_arith)
  obtain ⟨d, _, gd, hd⟩ := resetTail (n - 1) hg' (by head_arith) (by head_arith)
  have hcount : n - 1 + 1 = n := by head_arith
  have tail := ab.trans (bd.trans (de.trans (ef.trans (fg.trans (hcount ▸ gd)))))
  simp only [show (decide ((11 : Fin 17) = 14)).toNat = 0 from rfl,
    show (decide ((12 : Fin 17) = 14)).toNat = 0 from rfl,
    show (decide ((13 : Fin 17) = 14)).toNat = 0 from rfl, Nat.zero_add] at tail
  refine ⟨d, _, Walk.firstReturn hc.1 ca tail hd.1, ?_⟩
  change At 0 0 (layout ((n + 1 : Nat) : Int) ((max K (n + 1) : Nat) : Int)
    [((n + 1 : Nat) : Int) - 1]) d
  rw [int_max]
  convert hd using 3 <;> head_arith


/-- Move the value hole one cell left and reach E just right of the erased marker. -/
private theorem halveScan {n K i h : Int} {c : Cfg}
    (hc : At 1 (i + 1) (layout n K [i, h]) c)
    (hi : 0 ≤ i) (hgap : i + 1 < h) (hK : h < K) :
    ∃ d t, Walk c t 0 d ∧ At 4 (i + 1) (layout n K [h - 1]) d := by
  obtain ⟨a, _, ca, ha⟩ := rightTo (y := h) hc (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨b, ab, hb⟩ := walkStep (g := layout n K [i])
    ha (by decide) (r := 0) (by cells) (w := 1) (dir := .left) (q' := 2)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨d, bd, hd⟩ := walkStep (g := layout n K [i, h - 1])
    hb (by decide) (r := 1) (by cells) (w := 0) (dir := .left) (q' := 3)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨e, _, de, he⟩ := leftTo (y := i) hd (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨f, ef, hf⟩ := walkStep (g := layout n K [h - 1])
    he (by decide) (r := 0) (by cells) (w := 1) (dir := .right) (q' := 4)
      (transition_rows _ _) (by intro p; cells)
  exact ⟨f, _, ca.trans (ab.trans (bd.trans (de.trans ef))), hf⟩

/-- Each completed shuttle moves the marker right and the value hole left. -/
private theorem halveRounds {n K : Int} (r : Nat) {i h : Int} {c : Cfg}
    (hc : At 1 (i + 1) (layout n K [i, h]) c)
    (hi : 0 ≤ i) (hgap : i + 2 * (r : Int) < h) (hK : h < K) :
    ∃ d t, Walk c t 0 d ∧ At 1 (i + r + 1) (layout n K [i + r, h - r]) d := by
  induction r generalizing i h c with
  | zero => exact ⟨c, 0, Walk.nil c, by simpa using hc⟩
  | succ r ih =>
    obtain ⟨a, _, ca, ha⟩ := halveScan hc hi (by head_arith) hK
    obtain ⟨b, ab, hb⟩ := walkStep (g := layout n K [i + 1, h - 1])
      ha (by decide) (r := 1) (by cells) (w := 0) (dir := .right) (q' := 1)
      (transition_rows _ _) (by intro p; cells)
    obtain ⟨d, _, bd, hd⟩ := ih hb (by head_arith) (by head_arith) (by head_arith)
    have hm : i + ((r + 1 : Nat) : Int) = i + 1 + r := by omega
    have hv : h - ((r + 1 : Nat) : Int) = h - 1 - r := by omega
    exact ⟨d, _, ca.trans (ab.trans bd), by simpa only [hm, hv] using hd⟩

private theorem arithmeticStart {n v K : Nat} {c : Cfg} (hc : C n v K c)
    (hv : 1 < v) (hK : v ≤ K) :
    ∃ d, beeper.machine.step c = some d ∧ At 1 1 (layout n K [0, (v : Int) - 1]) d :=
  stepAt (g := layout n K [0, (v : Int) - 1]) (show At 0 0 _ c from hc)
    (r := 1) (by cells) (w := 0) (dir := .right) (q' := 1) (transition_rows _ _) (by intro p; cells)

public theorem even {n k K : Nat} (hk : 0 < k) (hK : 2 * k ≤ K) {c : Cfg}
    (hc : C n (2 * k) K c) :
    ∃ d t, FirstReturn c t 0 d ∧ C n k K d := by
  obtain ⟨a, ca, ha⟩ := arithmeticStart hc (by head_arith) hK
  obtain ⟨b, _, ab, hb⟩ := halveRounds (i := 0) (k - 1) ha (by head_arith) (by head_arith) (by head_arith)
  have hb' : At 1 k (layout n K [(k : Int) - 1, k]) b := by
    have hm : (0 : Int) + ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hh : (0 : Int) + ((k - 1 : Nat) : Int) + 1 = k := by omega
    have hv : ((2 * k : Nat) : Int) - 1 - ((k - 1 : Nat) : Int) = (k : Int) := by omega
    rw [hh, hm, hv] at hb
    exact hb
  obtain ⟨d, bd, hd⟩ := walkStep (g := layout n K [(k : Int) - 1])
    hb' (by decide) (r := 0) (by cells) (w := 1) (dir := .left) (q' := 2)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨e, de, he⟩ := walkStep (g := layout n K [(k : Int) - 1])
    hd (by decide) (r := 0) (by cells) (w := 0) (dir := .left) (q' := 10)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨f, _, ef, hf⟩ := leftTo (y := -1) he (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨g, fg, hg⟩ := walkStep (g := layout n K [(k : Int) - 1])
    hf (by decide) (r := 0) (by cells) (w := 0) (dir := .right) (q' := 0)
      (transition_rows _ _) (by intro p; cells)
  exact ⟨g, _, Walk.firstReturn hc.1 ca (ab.trans (bd.trans (de.trans (ef.trans fg)))) hg.1, hg⟩

/-- I/J/F/G advance the hole by two and leave H just left of the old marker. -/
private theorem oddRound {n K i h : Int} {c : Cfg}
    (hc : At 8 (i + 1) (layout n (max K (h + 1)) [i, h]) c) (hi : 0 ≤ i) (hh : i < h) :
    ∃ d t, Walk c t 0 d ∧ At 7 (i - 1) (layout n (max K (h + 3)) [h + 2]) d := by
  obtain ⟨a, _, ca, ha⟩ := rightTo (y := h) hc (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨b, ab, hb⟩ := walkStep (g := layout n (max K (h + 1)) [i])
    ha (by decide) (r := 0) (by cells) (w := 1) (dir := .right) (q' := 9)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨d, bd, hd⟩ := walkStep (g := layout n (max K (h + 2)) [i])
    hb (by decide) rfl (rowJ _) (by intro p; cells)
  obtain ⟨e, de, he⟩ := walkStep (g := layout n (max K (h + 3)) [i, h + 2])
    hd (by decide) rfl (rowF _) (by intro p; cells)
  obtain ⟨f, _, ef, hf⟩ := leftTo (y := i) he (by head_arith) (by decide) (by decide)
    (transition_rows _ _)
    (by intro p hp hq; cells)
  obtain ⟨g, fg, hg⟩ := walkStep (g := layout n (max K (h + 3)) [h + 2])
    hf (by decide) (r := 0) (by cells) (w := 1) (dir := .left) (q' := 7)
      (transition_rows _ _) (by intro p; cells)
  exact ⟨g, _, ca.trans (ab.trans (bd.trans (de.trans (ef.trans fg)))), hg⟩

/-- H either places the next marker or returns through the separator. -/
private theorem oddTail {n K : Int} (i : Nat) {h : Int} {c : Cfg}
    (hc : At 8 ((i : Int) + 1) (layout n (max K (h + 1)) [i, h]) c) (hh : (i : Int) < h) :
    ∃ d t, Walk c t 0 d ∧
      At 0 0 (layout n (max K (h + 2 * i + 3)) [h + 2 * i + 2]) d := by
  induction i generalizing h c with
  | zero =>
    obtain ⟨a, _, ca, ha⟩ := oddRound hc (by head_arith) hh
    obtain ⟨d, ad, hd⟩ := walkStep (g := layout n (max K (h + 3)) [h + 2])
      ha (by decide) (r := 0) (by cells) (w := 0) (dir := .right) (q' := 0)
      (transition_rows _ _) (by intro p; cells)
    exact ⟨d, _, ca.trans ad, by simpa [moveHead] using hd⟩
  | succ i ih =>
    obtain ⟨a, _, ca, ha⟩ := oddRound hc (by head_arith) hh
    obtain ⟨b, ab, hb⟩ := walkStep (g := layout n (max K (h + 3)) [i, h + 2])
      ha (by decide) (r := 1) (by cells) (w := 0) (dir := .right) (q' := 8)
      (transition_rows _ _) (by intro p; cells)
    have hb' : At 8 ((i : Int) + 1) (layout n (max K ((h + 2) + 1)) [i, h + 2]) b := by
      convert hb using 3 <;> head_arith
    obtain ⟨d, _, bd, hd⟩ := ih hb' (by head_arith)
    exact ⟨d, _, ca.trans (ab.trans bd), by convert hd using 3 <;> head_arith⟩

public theorem odd {n k K : Nat} (hk : 0 < k) (hK : 2 * k + 1 ≤ K) {c : Cfg}
    (hc : C n (2 * k + 1) K c) :
    ∃ d t, FirstReturn c t 0 d ∧ C n (3 * k + 2) (max K (3 * k + 2)) d := by
  obtain ⟨a, ca, ha⟩ := arithmeticStart hc (by head_arith) hK
  obtain ⟨b, _, ab, hb⟩ := halveRounds (i := 0) (k - 1) ha (by head_arith) (by head_arith) (by head_arith)
  have hb' : At 1 k (layout n K [(k : Int) - 1, (k : Int) + 1]) b := by
    have hm : (0 : Int) + ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hh : (0 : Int) + ((k - 1 : Nat) : Int) + 1 = k := by omega
    have hv : ((2 * k + 1 : Nat) : Int) - 1 - ((k - 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hh, hm, hv] at hb
    exact hb
  obtain ⟨d, _, bd, hd⟩ := halveScan (i := (k : Int) - 1) (hb'.rehead (by head_arith))
    (by head_arith) (by head_arith) (by head_arith)
  obtain ⟨e, de, he⟩ := walkStep (g := layout n K [k])
    hd (by decide) (r := 0) (by cells) (w := 0) (dir := .right) (q' := 5)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨f, ef, hf⟩ := walkStep (g := layout n K [k, (k : Int) + 1])
    he (by decide) rfl (rowF _) (by intro p; cells)
  obtain ⟨g, fg, hg⟩ := walkStep (g := layout n K [(k : Int) + 1])
    hf (by decide) (r := 0) (by cells) (w := 1) (dir := .left) (q' := 7)
      (transition_rows _ _) (by intro p; cells)
  obtain ⟨i, gi, hi⟩ := walkStep (g := layout n K [(k : Int) - 1, (k : Int) + 1])
    hg (by decide) (r := 1) (by cells) (w := 0) (dir := .right) (q' := 8)
      (transition_rows _ _) (by intro p; cells)
  have hi' : At 8 (((k - 1 : Nat) : Int) + 1)
      (layout n (max K (((k : Int) + 1) + 1)) [(k - 1 : Nat), (k : Int) + 1]) i := by
    rw [max_eq_left (by head_arith)]
    convert hi using 3 <;> head_arith
  obtain ⟨j, _, ij, hj⟩ := oddTail (k - 1) hi' (by head_arith)
  refine ⟨j, _, Walk.firstReturn hc.1 ca (ab.trans (bd.trans
    (de.trans (ef.trans (fg.trans (gi.trans ij)))))) hj.1, ?_⟩
  change At 0 0 (layout n ((max K (3 * k + 2) : Nat) : Int) [((3 * k + 2 : Nat) : Int) - 1]) j
  rw [int_max]
  convert hj using 3 <;> head_arith


private def replay : Machine (Fin 17) (Fin 2) := ⟨fun q s => (rows.get q).get s⟩

private theorem machine_eq : beeper.machine = replay := by
  cases h : beeper.machine with
  | mk table =>
    congr 1
    funext q s
    simpa only [h] using transition_rows q s

private theorem startup_states (t : Fin 7) :
    (beeper.machine.runFrom t.val Machine.initial).map (·.state) =
      some (#v[0, 11, 12, 12, 13, 14, 0].get t) := by
  rw [machine_eq]
  fin_cases t <;> cbv

private theorem startup_noA (t : Fin 7) (hpos : 0 < t.val) (hlt : t.val < 6) :
    #v[(0 : Fin 17), 11, 12, 12, 13, 14, 0].get t ≠ 0 := by
  revert hpos hlt
  fin_cases t <;> decide

private theorem startup_beep (t : Fin 6) : beeper.beepAt (t.val + 1) = (t.val + 1 == 6) := by
  have hs := startup_states ⟨t.val, by omega⟩
  have hb : beeper.beepAt (t.val + 1) =
      ((beeper.machine.runFrom t.val Machine.initial).map (·.state)).any
        (fun q => decide (q = (14 : Fin 17))) := by
    rw [Option.any_map]
    rfl
  rw [hb, hs]
  fin_cases t <;> rfl

public theorem startup : ∃ d, FirstReturn Machine.initial 6 1 d ∧ C 2 2 2 d ∧
    ∀ t ≤ 6, beeper.beepAt t = (t == 6) := by
  obtain ⟨d, t, hd, hcfg⟩ := reset (by decide) (by decide) blank
  have hend : ∃ e, beeper.machine.runFrom 6 Machine.initial = some e ∧ e.state = 0 := by
    have hs := startup_states ⟨6, by decide⟩
    change (beeper.machine.runFrom 6 Machine.initial).map (·.state) = some 0 at hs
    cases h : beeper.machine.runFrom 6 Machine.initial with
    | none => simp [h] at hs
    | some e => exact ⟨e, rfl, by simpa [h] using hs⟩
  have ht : t = 6 := by
    rcases lt_trichotomy t 6 with h | h | h
    · have hp := hd.positive
      have hs := startup_states ⟨t, by omega⟩
      rw [hd.run, Option.map_some, hd.atA] at hs
      exact (startup_noA ⟨t, by omega⟩ hp h (Option.some.inj hs).symm).elim
    · exact h
    · obtain ⟨e, he, ha⟩ := hend
      exact (hd.noEarlier 6 (by decide) h e he ha).elim
  refine ⟨d, ht ▸ hd, hcfg, ?_⟩
  rintro (_ | t) ht
  · rfl
  · exact startup_beep ⟨t, by omega⟩

end Silmaril.Computability.BusyBeaver.Collatz17.Proofs
