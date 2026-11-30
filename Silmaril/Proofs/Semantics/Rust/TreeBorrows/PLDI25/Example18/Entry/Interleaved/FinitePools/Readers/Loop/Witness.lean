module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop
open PhaseScheduler.Peer (StablePermit)
open OpenCall (Program overwrite)
open Concurrent (PoolStep PoolSteps PoolSafe ScheduledRun FairDiverges)

private theorem overwrite_same {s : Sparse.State} {loc : Location} {v : Sparse.Scalar}
    (current : s.heap loc = some v) : overwrite s loc v = s := by
  have heap : (fun l => if l = loc then some v else s.heap l) = s.heap := by
    funext l
    by_cases same : l = loc
    · subst l; simp [current]
    · simp [same]
  unfold overwrite
  rw [heap]

theorem cycle_at {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State} {main : Thread}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s) :
    PoolSteps (Scheduled.Step program) (pool (main, s) [.inl call]) [1, 1, 1]
      (pool (main, overwrite s p.location v) [.inl call]) :=
  .cons (.run rfl (dispatch installed s))
    (.cons (.run rfl (store permit.toPermit)) (.cons (.run rfl (bind _)) .refl))

theorem cycle {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s) :
    PoolSteps (Scheduled.Step program) (parked s) [1, 1, 1] (parked (overwrite s p.location v)) :=
  cycle_at installed permit

private theorem only_peer {s : Sparse.State} {body e : Source.Expr} {i : Nat}
    (lookup : (pool (.inr (.val []), s) [.inl body]).threads[i]? = some (.inl e)) :
    i = 1 ∧ e = body := by
  rcases i with _ | i
  · cases lookup
  · rcases i with _ | i
    · cases lookup
      exact ⟨rfl, rfl⟩
    · cases lookup

private inductive CyclePhase (p : Sparse.Place) (v : Sparse.Scalar) (s : Sparse.State) : Pool → Prop where
  | call : CyclePhase p v s (parked s)
  | store : CyclePhase p v s (pool (.inr (.val []), s) [.inl (body p v)])
  | discard : CyclePhase p v s (pool (.inr (.val []), s) [.inl discard])

private theorem cycle_closes {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s : Sparse.State} {a b : Pool} {i : Nat}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s)
    (current : s.heap p.location = some v)
    (phase : CyclePhase p v s a) (actual : PoolStep (Scheduled.Step program) a i b) :
    CyclePhase p v s b := by
  cases phase <;> cases actual with
  | run lookup rule =>
    obtain ⟨rfl, rfl⟩ := only_peer lookup
    first
    | obtain ⟨rfl, rfl⟩ := dispatch_inv installed rule
      exact .store
    | obtain ⟨rfl, eq⟩ := store_inv permit.toPermit rule
      rw [eq, overwrite_same current]
      exact .discard
    | obtain ⟨rfl, rfl⟩ := bind_inv rule
      exact .call

theorem parked_safe {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s)
    (current : s.heap p.location = some v) : PoolSafe (Scheduled.Step program) (parked s) := by
  have invariant {a b : Pool} {schedule : List Nat} (phase : CyclePhase p v s a)
      (run : PoolSteps (Scheduled.Step program) a schedule b) : CyclePhase p v s b := by
    induction run with
    | refl => exact phase
    | cons head tail ih => exact ih (cycle_closes installed permit current phase head)
  intro schedule last run i expr lookup
  cases invariant .call run with
  | call =>
    obtain ⟨_, rfl⟩ := only_peer lookup
    exact ⟨_, _, dispatch installed s⟩
  | store =>
    obtain ⟨_, rfl⟩ := only_peer lookup
    exact ⟨_, _, store permit.toPermit⟩
  | discard =>
    obtain ⟨_, rfl⟩ := only_peer lookup
    exact ⟨_, _, bind s⟩

/-- Execute the first real cycle after a finite prefix, then repeat it.
The first round must cover the slots active at the prefix's start. -/
theorem fair_after_prefix {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s : Sparse.State} {first : Pool} {schedule : List Nat}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s)
    (pre : PoolSteps (Scheduled.Step program) first schedule (parked s))
    (coverage : ∀ i, first.Active i → i ∈ schedule ++ [1, 1, 1]) :
    FairDiverges (Scheduled.Step program) first := by
  let written := overwrite s p.location v
  have afterPermit : StablePermit p written := overwrite_permit permit p.location v
  have current : written.heap p.location = some v := by simp [written, overwrite]
  have repeats : PoolSteps (Scheduled.Step program) (parked written) [1, 1, 1] (parked written) := by
    simpa only [overwrite_same current] using cycle installed afterPermit
  let run : ScheduledRun (Scheduled.Step program) first := {
    pool := fun | 0 => first | _ + 1 => parked written
    schedule := fun | 0 => schedule ++ [1, 1, 1] | _ + 1 => [1, 1, 1]
    start := rfl
    steps := fun n => by
      cases n with
      | zero => exact Scheduled.Adequacy.append_steps pre (cycle installed permit)
      | succ _ => exact repeats
    nonempty := fun n => by cases n <;> simp }
  refine ⟨run, ?_⟩
  intro n i active
  cases n with
  | zero => exact coverage i active
  | succ _ =>
    obtain ⟨_, lookup⟩ := active
    obtain ⟨rfl, _⟩ := only_peer lookup
    simp [run]

theorem parked_fair {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s) :
    FairDiverges (Scheduled.Step program) (parked s) :=
  fair_after_prefix installed permit .refl (fun _ ⟨_, lookup⟩ => by
    obtain ⟨rfl, _⟩ := only_peer lookup
    simp)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop
