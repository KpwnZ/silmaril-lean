module

public import Silmaril.Computability.BusyBeaver.Collatz17.Defs
public import Silmaril.Computability.Collatz.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Collatz17.Execution
import Silmaril.Proofs.Computability.BusyBeaver.Collatz17.Orbit

public section

namespace Silmaril.Computability.BusyBeaver.Collatz17

/-- The typed machine and its exit observation are exactly the catalogue entry. -/
theorem exactBeeper : Cryptids.collatzBeeper = some ⟨program, beeper⟩ := Proofs.exactBeeper

/-- Blank tape is the first trial, with capacity one and the hole at cell zero. -/
theorem blank : C 1 1 1 Machine.initial := Proofs.blank

/-- A state, head position and all absolute cells determine the configuration. -/
theorem C.unique {n v K : Nat} {c d : Cfg} (hc : C n v K c) (hd : C n v K d) : c = d :=
  Proofs.C.unique hc hd

/-- The blank run takes six literal transitions to start trial two.
The only beep in this prefix is the sixth attempt. -/
theorem startup : ∃ d, FirstReturn Machine.initial 6 1 d ∧ C 2 2 2 d ∧
    ∀ t ≤ 6, beeper.beepAt t = (t == 6) :=
  Proofs.startup

/-- The two arithmetic macros are silent at every observed attempt. -/
theorem count_zero_iff (c : Cfg) (steps : Nat) :
    beepCountFrom c steps = 0 ↔ ∀ t ≤ steps, beeper.beepAtFrom c t = false :=
  Proofs.count_zero_iff c steps

/-- An even value is halved at the first return to A. -/
theorem even {n k K : Nat} (hk : 0 < k) (hK : 2 * k ≤ K) {c : Cfg}
    (hc : C n (2 * k) K c) :
    ∃ d t, FirstReturn c t 0 d ∧ C n k K d :=
  Proofs.even hk hK hc

/-- An odd value greater than one takes a shortcut Collatz step at the first return to A.
The active field grows if needed. -/
theorem odd {n k K : Nat} (hk : 0 < k) (hK : 2 * k + 1 ≤ K) {c : Cfg}
    (hc : C n (2 * k + 1) K c) :
    ∃ d t, FirstReturn c t 0 d ∧ C n (3 * k + 2) (max K (3 * k + 2)) d :=
  Proofs.odd hk hK hc

/-- A value of one emits exactly `n` beeps and starts trial `n + 1` on the first return to A. -/
theorem reset {n K : Nat} (hn : 0 < n) (hK : 0 < K) {c : Cfg} (hc : C n 1 K c) :
    ∃ d t, FirstReturn c t n d ∧ C (n + 1) (n + 1) (max K (n + 1)) d :=
  Proofs.reset hn hK hc

/-- The blank run eventually stops beeping exactly when a positive ordinary Collatz
counterexample exists. -/
theorem eventuallySilent_iff : beeper.EventuallySilent ↔ ∃ n, Collatz.IsCounterexample n :=
  Proofs.eventuallySilent_iff

/-- The blank run beeps infinitely often exactly when ordinary Collatz holds. -/
theorem infinitelyOften_iff : beeper.InfinitelyOften ↔ Collatz.Conjecture :=
  Proofs.infinitelyOften_iff

/-- The least positive counterexample determines the total number of beeps. -/
theorem least_counterexample_count {b : Nat} (hb : Collatz.IsCounterexample b)
    (earlier : ∀ n, 0 < n → n < b → Collatz.OrbitHalts n) :
    ∃ cutoff, beepCountFrom Machine.initial cutoff = b * (b - 1) / 2 ∧
      ∀ t > cutoff, beeper.beepAt t = false :=
  Proofs.least_counterexample_count hb earlier

end Silmaril.Computability.BusyBeaver.Collatz17
