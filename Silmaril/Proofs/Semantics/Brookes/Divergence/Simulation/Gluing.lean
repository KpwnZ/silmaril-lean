module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes.Divergence

universe u v x

variable {Store : Type u} {A : Type v} {X : Type x}
variable {machine : Machine Store X A}

private def before (start : X × Store) (log : List (Machine.Move Store X)) : Nat → X × Store
  | 0 => start
  | n + 1 => (log[n]?.map Prod.snd).getD start

private theorem step_at {start finish : X × Store} {log : List (Machine.Move Store X)}
    (path : machine.Path start log finish) (n : Nat) (hn : n < log.length) :
    machine.Steps (before start log n).1 log[n].1 log[n].2.1 ∧
      log[n].1.Realizes (before start log n).2 log[n].2.2 := by
  induction path generalizing n with
  | nil => simp at hn
  | @cons x next s t label log finish hs hr _ ih =>
    cases n with
    | zero => exact ⟨hs, hr⟩
    | succ n =>
      have htail : n < log.length := Nat.lt_of_succ_lt_succ hn
      cases n with
      | zero => exact ih 0 htail
      | succ n =>
        have hprev : n < log.length := Nat.lt_of_succ_lt htail
        simpa [before, List.getElem?_eq_getElem hprev] using ih (n + 1) htail

/-- Compatible execution logs of unbounded length determine one infinite run.
Every log remains a literal microstep prefix of that run. -/
theorem glue {start : X × Store}
    (logs : Nat → List (Machine.Move Store X)) (finish : Nat → X × Store)
    (paths : ∀ n, machine.Path start (logs n) (finish n))
    (extend : ∀ i j, i ≤ j → logs i <+: logs j)
    (unbounded : ∀ n, ∃ i, n < (logs i).length) :
    ∃ run : machine.InfiniteRun start.1 start.2,
      ∀ i, run.prefix (logs i).length = Machine.Path.visible (logs i) := by
  classical
  let move (n : Nat) : Machine.Move Store X :=
    (logs (unbounded n).choose)[n]'(unbounded n).choose_spec
  have move_eq (i n : Nat) (hn : n < (logs i).length) : move n = (logs i)[n] := by
    let j := (unbounded n).choose
    have left := (extend j (max j i) (Nat.le_max_left ..)).getElem (unbounded n).choose_spec
    have right := (extend i (max j i) (Nat.le_max_right ..)).getElem hn
    exact left.trans right.symm
  let config : Nat → X × Store
    | 0 => start
    | n + 1 => (move n).2
  have config_eq (i n : Nat) (hn : n ≤ (logs i).length) :
      config n = before start (logs i) n := by
    cases n with
    | zero => rfl
    | succ n =>
      have hlt : n < (logs i).length := hn
      simp [config, before, move_eq i n hlt, List.getElem?_eq_getElem hlt]
  have step (n : Nat) :
      machine.Steps (config n).1 (move n).1 (config (n + 1)).1 ∧
        (move n).1.Realizes (config n).2 (config (n + 1)).2 := by
    obtain ⟨i, hi⟩ := unbounded n
    change machine.Steps (config n).1 (move n).1 (move n).2.1 ∧
      (move n).1.Realizes (config n).2 (move n).2.2
    rw [config_eq i n (Nat.le_of_lt hi), move_eq i n hi]
    exact step_at (paths i) n hi
  let run : machine.InfiniteRun start.1 start.2 :=
    { control := fun n => (config n).1
      store := fun n => (config n).2
      label := fun n => (move n).1
      starts := rfl
      initialStore := rfl
      steps := fun n => (step n).1
      realizes := fun n => (step n).2 }
  refine ⟨run, fun i => ?_⟩
  have traced (n : Nat) (hn : n ≤ (logs i).length) :
      run.prefix n = Machine.Path.visible ((logs i).take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < (logs i).length := hn
      rw [Machine.InfiniteRun.prefix, ih (Nat.le_of_lt hlt), List.take_succ_eq_append_getElem hlt]
      change _ ++ (move n).1.trace = _
      rw [move_eq i n hlt]
      simp only [Machine.Path.visible, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simpa using traced (logs i).length (Nat.le_refl _)

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
