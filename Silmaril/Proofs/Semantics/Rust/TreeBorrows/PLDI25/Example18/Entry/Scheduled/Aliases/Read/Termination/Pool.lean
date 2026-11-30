module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Code

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (Slot runtimePool)
open Concurrent (PoolStep PoolSteps FairDiverges)

private theorem set_rank {threads : List Thread} {i : Nat} {before after : Thread}
    (lookup : threads[i]? = some before) (drop : threadRank after + 1 = threadRank before) :
    ((threads.set i after).map threadRank).sum + 1 = (threads.map threadRank).sum := by
  induction threads generalizing i with
  | nil => cases i <;> cases lookup
  | cons head tail ih =>
    cases i with
    | zero =>
      cases lookup
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      have dec := ih (i := i) lookup
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem finite_pool_step {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {t t' : Pool} {i : Nat}
    (code : FinitePoolCode t) (actual : PoolStep (Step program) t i t') :
    FinitePoolCode t' ∧ poolRank t' + 1 = poolRank t := by
  cases actual with
  | @run e next state lookup step =>
    obtain ⟨closed, rank⟩ := finite_step tables (code lookup) step
    refine ⟨?_, set_rank lookup rank⟩
    intro j out atSlot
    change (t.threads.set i next)[j]? = some (.inl out) at atSlot
    by_cases same : j = i
    · subst j
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1] at atSlot
      exact closed out (Option.some.inj atSlot)
    · rw [List.getElem?_set_ne (Ne.symm same)] at atSlot
      exact code atSlot

theorem finite_pool_run {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {t t' : Pool} {schedule : List Nat}
    (code : FinitePoolCode t) (run : PoolSteps (Step program) t schedule t') :
    FinitePoolCode t' ∧ poolRank t' + schedule.length = poolRank t := by
  induction run with
  | refl => exact ⟨code, rfl⟩
  | cons actual rest ih =>
    obtain ⟨mid, drop⟩ := finite_pool_step tables code actual
    obtain ⟨closed, rank⟩ := ih mid
    exact ⟨closed, by simp only [List.length_cons]; omega⟩

theorem finite_pool_bound {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {t : Pool} (code : FinitePoolCode t) :
    SelectionBound program t (poolRank t) := by
  intro schedule last run
  have eq := (finite_pool_run tables code run).2
  omega

theorem no_fair_of_bound {program : OpenCall.Program} {a : Pool} {budget : Nat}
    (bounded : SelectionBound program a budget) : ¬ FairDiverges (Step program) a := by
  rintro ⟨run, _⟩
  have reached (n : Nat) : ∃ schedule, PoolSteps (Step program) a schedule (run.pool n) ∧
      n ≤ schedule.length := by
    induction n with
    | zero =>
      rw [run.start]
      exact ⟨[], .refl, by simp⟩
    | succ n ih =>
      obtain ⟨schedule, replay, length⟩ := ih
      refine ⟨_, Adequacy.append_steps replay (run.steps n), ?_⟩
      have positive : 0 < (run.schedule n).length := List.length_pos_iff.mpr (run.nonempty n)
      simp only [List.length_append]
      omega
  obtain ⟨schedule, replay, longer⟩ := reached (budget + 1)
  have shorter := bounded replay
  omega

private theorem singleton_index {a : Thread} {i : Nat} {e : Source.Expr}
    (lookup : [a][i]? = some (.inl e)) : i = 0 := by cases i <;> simp_all

theorem prefix_bound {program : OpenCall.Program} {a b : Slot} {n budget : Nat}
    (pre : Prefix program n a b) (bounded : SelectionBound program (runtimePool b) budget) :
    SelectionBound program (runtimePool a) (n + budget) := by
  induction pre with
  | done =>
    intro schedule last run
    simpa only [Nat.zero_add] using bounded run
  | advance first unique _ ih =>
    intro schedule last run
    cases run with
    | refl => simp
    | cons chosen rest =>
      cases chosen with
      | run atSlot effect =>
        have atZero := singleton_index atSlot
        subst_vars
        have exprEq := Sum.inl.inj (Option.some.inj atSlot)
        subst_vars
        cases unique effect
        have length := ih bounded rest
        simp only [List.length_cons]
        omega

theorem singleton_bound {program : OpenCall.Program} {pF pG : Sparse.Place}
    (tables : ReaderTables program pF pG) {e : Source.Expr} {s : Sparse.State} (code : FiniteCode e) :
    SelectionBound program (runtimePool (.inl e, s)) (codeRank e) :=
  finite_pool_bound tables (by
    intro i out lookup
    have zero := singleton_index lookup
    subst i
    cases lookup
    exact code)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination
