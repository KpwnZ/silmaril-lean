module

public import Silmaril.Computability.Collatz.Defs
import Silmaril.Proofs.Computability.Collatz.Search

public section

namespace Silmaril.Computability.Collatz

/-- Every ordinary iterate of a positive input is positive. -/
theorem iterate_pos {k n : Nat} (hn : 0 < n) : 0 < iterate k n :=
  Proofs.Computability.Collatz.iterate_pos hn

/-- A shortcut step counts as one ordinary update on an even input and two on an odd input. -/
theorem acceleratedStep_eq_iterate (n : Nat) :
    acceleratedStep n = if n % 2 = 0 then iterate 1 n else iterate 2 n :=
  Proofs.Computability.Collatz.acceleratedStep_eq_iterate n

/-- The executable checker accepts exactly the specified cycle certificates. -/
theorem checkCycle_eq_true (w : CycleWitness) :
    checkCycle w = true ↔ IsNontrivialCycle w :=
  Proofs.Computability.Collatz.checkCycle_eq_true w

/-- A positive cycle avoiding 1 gives a counterexample, even beyond its first lap. -/
theorem counterexample_of_cycle {w : CycleWitness} (h : IsNontrivialCycle w) :
    IsCounterexample w.start :=
  Proofs.Computability.Collatz.counterexample_of_cycle h

/-- The diagonal enumerates all positive pairs with the specified sum. -/
theorem mem_diagonal_iff {w : CycleWitness} {d : Nat} :
    w ∈ diagonal d ↔ 0 < w.start ∧ 0 < w.period ∧ w.start + w.period = d + 2 :=
  Proofs.Computability.Collatz.mem_diagonal_iff

/-- The next diagonal is searched only while there has been no hit. -/
theorem searchWithin_succ (stages : Nat) :
    searchWithin (stages + 1) =
      (searchWithin stages).orElse (fun _ => searchStage stages) :=
  Proofs.Computability.Collatz.searchWithin_succ stages

/-- Once found, the first witness persists when the search bound is increased. -/
theorem searchWithin_persistent {stages more : Nat} {w : CycleWitness}
    (hle : stages ≤ more) (h : searchWithin stages = some w) :
    searchWithin more = some w :=
  Proofs.Computability.Collatz.searchWithin_persistent hle h

/-- Every bounded hit is a valid cycle within the searched sum bound. -/
theorem searchWithin_sound {stages : Nat} {w : CycleWitness}
    (h : searchWithin stages = some w) :
    IsNontrivialCycle w ∧ w.start + w.period ≤ stages + 1 :=
  Proofs.Computability.Collatz.searchWithin_sound h

/-- Exhausting a bounded search rules out precisely the cycles within its sum bound. -/
theorem searchWithin_eq_none_iff (stages : Nat) :
    searchWithin stages = none ↔
      ∀ w, w.start + w.period ≤ stages + 1 → ¬ IsNontrivialCycle w :=
  Proofs.Computability.Collatz.searchWithin_eq_none_iff stages

/-- Every return of the unbounded search gives a genuine positive counterexample. -/
theorem returns_counterexample {w : CycleWitness} (h : Returns w) :
    IsCounterexample w.start := by
  obtain ⟨stages, hhit⟩ := h
  exact counterexample_of_cycle (searchWithin_sound hhit).1

/-- The unbounded search returns exactly when a nontrivial positive cycle exists. -/
theorem exists_returns_iff : (∃ w, Returns w) ↔ ∃ w, IsNontrivialCycle w :=
  Proofs.Computability.Collatz.exists_returns_iff

end Silmaril.Computability.Collatz
