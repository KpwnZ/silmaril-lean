module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open PhaseScheduler (Slot runtimePool)
open Concurrent (PoolSteps LocalSteps PoolSafe)

private theorem singleton_local {step : OpenCall.LeafStep} {a b : Example18.Pool}
    {schedule : List Nat} (run : PoolSteps step a schedule b) {thread : Thread}
    (one : a.threads = [thread]) :
    ∃ next, b.threads = [next] ∧ schedule = List.replicate schedule.length 0 ∧
      LocalSteps step schedule.length thread a.state next b.state := by
  induction run generalizing thread with
  | refl => exact ⟨thread, one, rfl, .refl⟩
  | @cons _ _ _ i _ head _ ih =>
    cases head with
    | @run e next state lookup edge =>
      rw [one] at lookup
      cases i with
      | zero =>
        have same : thread = .inl e := Option.some.inj lookup
        subst thread
        obtain ⟨last, found, order, tail⟩ := ih (thread := next) (by simp [Concurrent.Pool.replace, one])
        exact ⟨last, found, congrArg (0 :: ·) order, .cons edge tail⟩
      | succ i => simp at lookup

/-- Replay a singleton run at any physical index, using the same shared
states and leaving all other physical slots unselected. -/
theorem replay_slot {step : OpenCall.LeafStep} {a last : Example18.Pool} {i : Nat}
    {thread : Thread} {schedule : List Nat} (lookup : a.threads[i]? = some thread)
    (run : PoolSteps step (runtimePool (thread, a.state)) schedule last) :
    ∃ next, last.threads = [next] ∧
      PoolSteps step a (List.replicate schedule.length i) (a.replace i next last.state) ∧
      (a.replace i next last.state).threads[i]? = some next := by
  obtain ⟨next, shape, _, localRun⟩ := singleton_local run rfl
  exact ⟨next, shape, localRun.toPool lookup, replace_selected lookup⟩

theorem project_safe {step : OpenCall.LeafStep} {a : Example18.Pool} {i : Nat} {thread : Thread}
    (lookup : a.threads[i]? = some thread) (safe : PoolSafe step a) :
    PoolSafe step (runtimePool (thread, a.state)) := by
  intro _ last run j e found
  obtain ⟨next, shape, replay, atSlot⟩ := replay_slot lookup run
  rw [shape] at found
  cases j with
  | zero =>
    have same : next = .inl e := Option.some.inj found
    exact safe replay (i := i) (atSlot.trans (congrArg some same))
  | succ j => simp at found

theorem project_reached_safe {step : OpenCall.LeafStep} {initial reached : Example18.Pool}
    {schedule : List Nat} {i : Nat} {thread : Thread}
    (run : PoolSteps step initial schedule reached) (safe : PoolSafe step initial)
    (lookup : reached.threads[i]? = some thread) :
    PoolSafe step (runtimePool (thread, reached.state)) := by
  apply project_safe lookup
  intro _ _ later _ _ found
  exact safe (Entry.Scheduled.Adequacy.append_steps run later) found

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
