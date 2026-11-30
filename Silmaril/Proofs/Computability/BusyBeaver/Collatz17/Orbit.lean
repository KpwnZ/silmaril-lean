module

public import Silmaril.Computability.BusyBeaver.Collatz17.Defs
public import Silmaril.Computability.Collatz.Thms
import Silmaril.Computability.BusyBeaver.Beeping.Thms
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Collatz17.Execution

namespace Silmaril.Computability.BusyBeaver.Collatz17.Proofs

private theorem beep_add {c d : Cfg} {i : Nat} (h : beeper.machine.runFrom i c = some d)
    (j : Nat) (hj : 0 < j) : beeper.beepAtFrom c (i + j) = beeper.beepAtFrom d j := by
  cases j with
  | zero => omega
  | succ j =>
    change (beeper.machine.runFrom (i + j) c).any _ = (beeper.machine.runFrom j d).any _
    rw [beeper.machine.runFrom_add, h, Option.bind_some]

private theorem count_add {c d : Cfg} {i : Nat} (h : beeper.machine.runFrom i c = some d)
    (j : Nat) : beepCountFrom c (i + j) = beepCountFrom c i + beepCountFrom d j := by
  induction j with
  | zero => simp [beepCountFrom]
  | succ j ih =>
    change (beeper.beepAtFrom c (i + (j + 1))).toNat + beepCountFrom c (i + j) =
      beepCountFrom c i + ((beeper.beepAtFrom d (j + 1)).toNat + beepCountFrom d j)
    rw [beep_add h (j + 1) (by omega), ih]
    omega

public theorem count_zero_iff (c : Cfg) (steps : Nat) :
    beepCountFrom c steps = 0 ↔ ∀ t ≤ steps, beeper.beepAtFrom c t = false := by
  induction steps with
  | zero => simp [beepCountFrom, BeepingMachine.beepAtFrom]
  | succ s ih =>
    rw [beepCountFrom, Nat.add_eq_zero_iff, ih, Bool.toNat_eq_zero]
    constructor
    · rintro ⟨hs, hprev⟩ t ht
      by_cases he : t = s + 1
      · exact he ▸ hs
      · exact hprev t (by omega)
    · intro h
      exact ⟨h _ (by omega), fun t ht => h t (by omega)⟩

private theorem iterate_add (i j v : Nat) :
    Collatz.iterate (i + j) v = Collatz.iterate j (Collatz.iterate i v) := by
  induction i generalizing v with
  | zero => simp [Collatz.iterate]
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step v)

private theorem shortcut_pos {v : Nat} (hv : 0 < v) : 0 < Collatz.acceleratedStep v := by
  rw [Collatz.acceleratedStep_eq_iterate]
  split <;> exact Collatz.iterate_pos hv

private theorem shortcutRule {n v K : Nat} {c : Cfg} (hc : C n v K c) (hv : 1 < v) (hK : v ≤ K) :
    ∃ d steps K', FirstReturn c steps 0 d ∧
      C n (Collatz.acceleratedStep v) K' d ∧ Collatz.acceleratedStep v ≤ K' := by
  by_cases hp : v % 2 = 0
  · have he : v = 2 * (v / 2) := by omega
    have hs : Collatz.acceleratedStep v = v / 2 := ite_eq_left hp
    obtain ⟨d, steps, hd, hcfg⟩ := even (k := v / 2) (by omega) (by omega) (he ▸ hc)
    exact ⟨d, steps, K, hd, hs ▸ hcfg, by omega⟩
  · have he : v = 2 * (v / 2) + 1 := by omega
    have hs : Collatz.acceleratedStep v = 3 * (v / 2) + 2 := by
      rw [Collatz.acceleratedStep, ite_eq_right hp]
      omega
    obtain ⟨d, steps, hd, hcfg⟩ := odd (k := v / 2) (by omega) (by omega) (he ▸ hc)
    exact ⟨d, steps, max K (3 * (v / 2) + 2), hd, hs ▸ hcfg, hs ▸ le_max_right _ _⟩

private theorem shorter_after_shortcut {fuel v : Nat} (hv : v ≠ 1)
    (h : Collatz.iterate fuel v = 1) :
    ∃ f < fuel, Collatz.iterate f (Collatz.acceleratedStep v) = 1 := by
  rw [Collatz.acceleratedStep_eq_iterate]
  split
  next parity =>
    cases fuel with
    | zero => exact (hv h).elim
    | succ f => exact ⟨f, by omega, h⟩
  next parity =>
    cases fuel with
    | zero => exact (hv h).elim
    | succ fuel =>
      cases fuel with
      | zero =>
        simp [Collatz.iterate, Collatz.step, parity] at h
        omega
      | succ f => exact ⟨f, by omega, h⟩

private theorem quietToOne {n v K fuel : Nat} {c : Cfg} (hc : C n v K c) (hv : 0 < v)
    (hK : v ≤ K) (h : Collatz.iterate fuel v = 1) :
    ∃ d steps K', beeper.machine.runFrom steps c = some d ∧ beepCountFrom c steps = 0 ∧
      C n 1 K' d ∧ 1 ≤ K' := by
  induction fuel using Nat.strongRecOn generalizing v K c with
  | ind fuel ih =>
    by_cases hv1 : v = 1
    · subst v
      exact ⟨c, 0, K, rfl, rfl, hc, hK⟩
    · obtain ⟨d, t, K', hd, hcfg, hcap⟩ := shortcutRule hc (by omega) hK
      obtain ⟨f, hf, hhit⟩ := shorter_after_shortcut hv1 h
      obtain ⟨e, s, K'', he, hquiet, hecfg, hecap⟩ :=
        ih f hf hcfg (shortcut_pos hv) hcap hhit
      refine ⟨e, t + s, K'', ?_, ?_, hecfg, hecap⟩
      · rw [beeper.machine.runFrom_add, hd.run]; exact he
      · rw [count_add hd.run, hd.beeps, hquiet]

private theorem counterexample_shortcut {v : Nat} (h : Collatz.IsCounterexample v) :
    Collatz.IsCounterexample (Collatz.acceleratedStep v) := by
  refine ⟨shortcut_pos h.1, fun j hj => ?_⟩
  rw [Collatz.acceleratedStep_eq_iterate] at hj
  split at hj
  · exact h.2 (1 + j) ((iterate_add _ _ _).trans hj)
  · exact h.2 (2 + j) ((iterate_add _ _ _).trans hj)

private theorem quietPrefix {n v K : Nat} {c : Cfg} (hc : C n v K c) (hK : v ≤ K)
    (hv : Collatz.IsCounterexample v) (bound : Nat) :
    ∃ d steps, bound ≤ steps ∧ beeper.machine.runFrom steps c = some d ∧
      beepCountFrom c steps = 0 := by
  induction bound generalizing v K c with
  | zero => exact ⟨c, 0, Nat.le_refl _, rfl, rfl⟩
  | succ bound ih =>
    have hv1 : v ≠ 1 := hv.2 0
    obtain ⟨d, t, K', hd, hcfg, hcap⟩ := shortcutRule hc (by have := hv.1; omega) hK
    obtain ⟨e, s, hbound, he, hquiet⟩ := ih hcfg hcap (counterexample_shortcut hv)
    refine ⟨e, t + s, by have := hd.positive; omega, ?_, ?_⟩
    · rw [beeper.machine.runFrom_add, hd.run]; exact he
    · rw [count_add hd.run, hd.beeps, hquiet]

private theorem quietForever {n v K : Nat} {c : Cfg} (hc : C n v K c) (hK : v ≤ K)
    (hv : Collatz.IsCounterexample v) (t : Nat) : beeper.beepAtFrom c t = false := by
  obtain ⟨_, steps, hle, _, hquiet⟩ := quietPrefix hc hK hv t
  exact (count_zero_iff c steps).mp hquiet t hle

private def triangle : Nat → Nat
  | 0 => 0
  | k + 1 => triangle k + (k + 1)

private theorem triangle_double (k : Nat) : 2 * triangle k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangle, Nat.succ_mul k (k + 1 + 1), Nat.mul_succ k (k + 1), ← ih]
    omega

private theorem triangle_ge (k : Nat) : k ≤ triangle k := by
  cases k with
  | zero => omega
  | succ k => exact Nat.le_add_left (k + 1) (triangle k)

private theorem completed {k : Nat} (h : Collatz.EmitsAtLeast k) :
    ∃ c steps K, beeper.machine.runFrom steps Machine.initial = some c ∧
      beepCountFrom Machine.initial steps = triangle k ∧ C (k + 1) (k + 1) K c ∧ k + 1 ≤ K := by
  induction h with
  | zero => exact ⟨Machine.initial, 0, 1, rfl, rfl, blank, Nat.le_refl _⟩
  | @next k _ hhit ih =>
    obtain ⟨c, t, K, hc, hcount, hcfg, hcap⟩ := ih
    obtain ⟨fuel, hfuel⟩ := (Collatz.orbitHalts_iff (k + 1)).mp hhit
    obtain ⟨d, s, K', hd, hquiet, hdcfg, hdcap⟩ :=
      quietToOne hcfg (by omega) hcap hfuel
    obtain ⟨e, r, he, hecfg⟩ := reset (by omega) (by omega) hdcfg
    refine ⟨e, t + (s + r), max K' (k + 1 + 1), ?_, ?_, hecfg, le_max_right _ _⟩
    · rw [beeper.machine.runFrom_add, hc, Option.bind_some, beeper.machine.runFrom_add, hd]
      exact he.run
    · rw [count_add hc, count_add hd, hcount, hquiet, he.beeps]
      simp [triangle]

private theorem count_le (c : Cfg) (steps : Nat) : beepCountFrom c steps ≤ steps := by
  induction steps with
  | zero => simp [beepCountFrom]
  | succ s ih =>
    rw [beepCountFrom]
    cases beeper.beepAtFrom c (s + 1) <;> simp_all <;> omega

private theorem count_le_cutoff (c : Cfg) {cutoff : Nat}
    (h : ∀ t > cutoff, beeper.beepAtFrom c t = false) (steps : Nat) :
    beepCountFrom c steps ≤ cutoff := by
  induction steps with
  | zero => simp [beepCountFrom]
  | succ s ih =>
    by_cases hs : cutoff < s + 1
    · rw [beepCountFrom, h _ hs]
      simpa using ih
    · exact (count_le c _).trans (by omega)

private theorem infinitely_of_conjecture (h : Collatz.Conjecture) : beeper.InfinitelyOften := by
  classical
  intro cutoff
  by_contra! hquiet
  have hquiet' : ∀ t > cutoff, beeper.beepAtFrom Machine.initial t = false := by
    intro t ht
    have ht' := hquiet t ht
    cases hv : beeper.beepAt t <;> simp_all [BeepingMachine.beepAt]
  obtain ⟨_, steps, _, _, hcount, _, _⟩ :=
    completed (Collatz.emitsInfinitely_iff.mpr h (cutoff + 1))
  have hle := count_le_cutoff Machine.initial hquiet' steps
  rw [hcount] at hle
  have := triangle_ge (cutoff + 1)
  omega

private theorem silent_after_counterexample {k : Nat} (h : Collatz.EmitsAtLeast k)
    (hb : Collatz.IsCounterexample (k + 1)) :
    ∃ cutoff, beepCountFrom Machine.initial cutoff = triangle k ∧
      ∀ t > cutoff, beeper.beepAt t = false := by
  obtain ⟨c, cutoff, _, hc, hcount, hcfg, hcap⟩ := completed h
  refine ⟨cutoff, hcount, fun t ht => ?_⟩
  change beeper.beepAtFrom Machine.initial t = false
  rw [show t = cutoff + (t - cutoff) by omega, beep_add hc _ (by omega)]
  exact quietForever hcfg hcap hb _

public theorem least_counterexample_count {b : Nat} (hb : Collatz.IsCounterexample b)
    (earlier : ∀ n, 0 < n → n < b → Collatz.OrbitHalts n) :
    ∃ cutoff, beepCountFrom Machine.initial cutoff = b * (b - 1) / 2 ∧
      ∀ t > cutoff, beeper.beepAt t = false := by
  have he : b - 1 + 1 = b := by have := hb.1; omega
  have hp := (Collatz.emitsAtLeast_iff (b - 1)).mpr (fun n hn hle => earlier n hn (by omega))
  obtain ⟨cutoff, hcount, hsilent⟩ := silent_after_counterexample hp (he.symm ▸ hb)
  refine ⟨cutoff, ?_, hsilent⟩
  have ht := triangle_double (b - 1)
  rw [he, Nat.mul_comm (b - 1) b] at ht
  omega

public theorem eventuallySilent_iff : beeper.EventuallySilent ↔ ∃ n, Collatz.IsCounterexample n := by
  classical
  constructor
  · intro h
    by_contra! hn
    apply (beeper.eventuallySilent_iff_not_infinitelyOften.mp h)
    apply infinitely_of_conjecture
    intro n hpos
    by_contra! hnever
    exact hn n ⟨hpos, hnever⟩
  · intro h
    obtain ⟨k, hp, hnext⟩ := Collatz.eventuallyQuiet_iff.mpr h
    have hb : Collatz.IsCounterexample (k + 1) := ⟨by omega, fun fuel hf =>
      hnext (.next hp ((Collatz.orbitHalts_iff _).mpr ⟨fuel, hf⟩))⟩
    obtain ⟨cutoff, _, hquiet⟩ := silent_after_counterexample hp hb
    exact ⟨cutoff, hquiet⟩

public theorem infinitelyOften_iff : beeper.InfinitelyOften ↔ Collatz.Conjecture := by
  classical
  refine ⟨fun h n hn => ?_, infinitely_of_conjecture⟩
  by_contra! hnever
  exact (beeper.eventuallySilent_iff_not_infinitelyOften.mp
    (eventuallySilent_iff.mpr ⟨n, hn, hnever⟩)) h

end Silmaril.Computability.BusyBeaver.Collatz17.Proofs
