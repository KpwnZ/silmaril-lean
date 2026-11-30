module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Fair

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

private def layout (slot : Slot) (finished : Option Source.Result) : Pool :=
  ⟨slot.1 :: (finished.toList.map Sum.inr), slot.2⟩

private theorem active_zero {a : Slot} {finished : Option Source.Result} {i : Nat} {e : Source.Expr}
    (lookup : (layout a finished).threads[i]? = some (.inl e)) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    cases finished <;> cases i <;> simp [layout] at lookup

private theorem layout_inj (finished : Option Source.Result) : Function.Injective (fun a => layout a finished) := by
  intro a b equal
  apply Prod.ext
  · exact (List.cons.inj (congrArg Concurrent.Pool.threads equal)).1
  · exact congrArg Concurrent.Pool.state equal

private theorem move_run {program : OpenCall.Program} (oldTail newTail : Option Source.Result)
    {start last : Pool} {schedule : List Nat}
    (run : Concurrent.PoolSteps (Activation.Step program) start schedule last)
    {main : Slot} (shape : start = layout main oldTail) :
    ∃ after : Slot, last = layout after oldTail ∧
      Concurrent.PoolSteps (Activation.Step program) (layout main newTail) schedule (layout after newTail) := by
  induction run generalizing main with
  | refl => exact ⟨main, shape, .refl⟩
  | @cons start _ _ i _ edge _ ih =>
    subst start
    cases edge with
    | @run e next state lookup step =>
      have zero := active_zero lookup
      subst i
      obtain ⟨after, same, rest⟩ := ih (main := (next, state)) rfl
      exact ⟨after, same, .cons (.run lookup step) rest⟩

private theorem move_safe {program : OpenCall.Program} (oldTail newTail : Option Source.Result) {main : Slot}
    (safe : Concurrent.PoolSafe (Activation.Step program) (layout main oldTail)) :
    Concurrent.PoolSafe (Activation.Step program) (layout main newTail) := by
  intro schedule last run i e lookup
  obtain ⟨after, rfl, moved⟩ := move_run newTail oldTail run rfl
  have zero := active_zero lookup
  subst i
  exact safe moved (i := 0) lookup

private theorem move_fair {program : OpenCall.Program} (oldTail newTail : Option Source.Result) {main : Slot}
    (fair : Concurrent.FairDiverges (Activation.Step program) (layout main oldTail)) :
    Concurrent.FairDiverges (Activation.Step program) (layout main newTail) := by
  classical
  obtain ⟨run, fair⟩ := fair
  have shape (n : Nat) : ∃ a : Slot, run.pool n = layout a oldTail := by
    induction n with
    | zero => exact ⟨main, run.start⟩
    | succ n ih =>
      obtain ⟨a, same⟩ := ih
      obtain ⟨b, next, _⟩ := move_run oldTail newTail (run.steps n) same
      exact ⟨b, next⟩
  let mainAt (n : Nat) := (shape n).choose
  have atPool (n : Nat) : run.pool n = layout (mainAt n) oldTail := (shape n).choose_spec
  refine ⟨⟨fun n => layout (mainAt n) newTail, run.schedule, ?_, ?_, run.nonempty⟩, ?_⟩
  · exact congrArg (fun a => layout a newTail) (layout_inj oldTail ((atPool 0).symm.trans run.start))
  · intro n
    obtain ⟨b, after, steps⟩ := move_run oldTail newTail (run.steps n) (atPool n)
    have same := layout_inj oldTail (after.symm.trans (atPool (n + 1)))
    rwa [same] at steps
  · intro n i active
    obtain ⟨e, lookup⟩ := active
    have zero := active_zero lookup
    subst i
    exact fair n 0 ⟨e, (atPool n).symm ▸ lookup⟩

private theorem selected_or_unchanged {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (run : Concurrent.PoolSteps (Activation.Step program) p schedule q) (i : Nat)
    (omitted : i ∉ schedule) : q.threads[i]? = p.threads[i]? := by
  induction run with
  | refl => rfl
  | @cons _ _ _ j rest edge _ ih =>
    have other : i ≠ j := fun h => omitted (h ▸ List.mem_cons_self)
    have tail : i ∉ rest := fun h => omitted (List.mem_cons_of_mem j h)
    rw [ih tail]
    cases edge
    simp [Concurrent.Pool.replace, Ne.symm other]

private theorem prepend {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (before : Concurrent.PoolSteps (Activation.Step program) p schedule q)
    (fair : Concurrent.FairDiverges (Activation.Step program) q) :
    Concurrent.FairDiverges (Activation.Step program) p := by
  obtain ⟨run, fair⟩ := fair
  let joined : Concurrent.ScheduledRun (Activation.Step program) p :=
    ⟨fun n => match n with | 0 => p | n + 1 => run.pool (n + 1),
     fun n => match n with | 0 => schedule ++ run.schedule 0 | n + 1 => run.schedule (n + 1),
     rfl, by
       intro n
       cases n with
       | zero =>
         have start := congrArg (fun atStart =>
           Concurrent.PoolSteps (Activation.Step program) atStart (run.schedule 0) (run.pool 1)) run.start
         exact append_runs before (start.mp (run.steps 0))
       | succ n => exact run.steps (n + 1), by
       intro n
       cases n with
       | zero => simp [run.nonempty 0]
       | succ n => exact run.nonempty (n + 1)⟩
  refine ⟨joined, ?_⟩
  intro n i active
  cases n with
  | zero =>
    change i ∈ schedule ++ run.schedule 0
    rw [List.mem_append]
    by_cases scheduled : i ∈ schedule
    · exact .inl scheduled
    · obtain ⟨e, found⟩ := active
      have atStart : (run.pool 0).threads[i]? = some (.inl e) := by
        rw [run.start, selected_or_unchanged before i scheduled]
        exact found
      exact .inr (fair 0 i ⟨e, atStart⟩)
  | succ n => exact fair (n + 1) i active

private theorem minimum_round (rank : Nat → Nat) : ∃ n, ∀ i, rank n ≤ rank i := by
  have findMin (k : Nat) (hit : ∃ n, rank n = k) : ∃ n, ∀ i, rank n ≤ rank i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨n, eq⟩ := hit
      by_cases someLower : ∃ j, rank j < k
      · obtain ⟨j, lower⟩ := someLower
        exact ih _ lower ⟨j, rfl⟩
      · exact ⟨n, fun i => by
          rw [eq]
          exact Nat.le_of_not_gt (fun lt => someLower ⟨i, lt⟩)⟩
  exact findMin (rank 0) ⟨0, rfl⟩

private theorem reachable_round {program : OpenCall.Program} {p : Pool}
    (run : Concurrent.ScheduledRun (Activation.Step program) p) (n : Nat) :
    ∃ schedule, Concurrent.PoolSteps (Activation.Step program) p schedule (run.pool n) := by
  induction n with
  | zero => exact ⟨[], run.start.symm ▸ .refl⟩
  | succ n ih =>
    obtain ⟨schedule, before⟩ := ih
    exact ⟨schedule ++ run.schedule n, append_runs before (run.steps n)⟩

private theorem singleton_fair {m : Model} (programs : RelatedPrograms m) {t s : Slot}
    (phase : Phase m t s)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    (fair : Concurrent.FairDiverges (Activation.Step m.targetProgram) (runtimePool t)) :
    Concurrent.FairDiverges (Activation.Step m.sourceProgram) (runtimePool s) := by
  let sim := simulation m programs
  have related : sim.Related (packedPool t) (packedPool s) := by
    refine ⟨rfl, rfl, ?_⟩
    intro i target source targetAt sourceAt
    cases i with
    | zero =>
      simp only [packedPool, List.getElem?_cons_zero, Option.some.injEq] at targetAt sourceAt
      subst target
      subst source
      exact ⟨rfl, by simpa only [Pool.unpack_pack] using phase⟩
    | succ i => simp [packedPool] at targetAt
  exact Pool.unpack_fair (sim.matchFairDivergence (framed_finish programs) related
    (Pool.pack_safe safe) (Pool.pack_fair fair))

theorem match_fair {m : Model} {p : Sparse.Place} {target source : Pool}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (diverges : Concurrent.FairDiverges (Activation.Step m.targetProgram) target) :
    Concurrent.FairDiverges (Activation.Step m.sourceProgram) source := by
  obtain ⟨run, fair⟩ := diverges
  obtain ⟨n, minimum⟩ := minimum_round (fun k => peerRank (run.pool k))
  obtain ⟨_, targetPrefix⟩ := reachable_round run n
  obtain ⟨_, sourceLast, sourcePrefix, paired, _⟩ :=
    match_pool_steps programs policy related safe targetPrefix
  have stop : ¬ (run.pool n).Active 1 := by
    intro active
    obtain ⟨_, _, _, _, _, less⟩ :=
      match_pool_steps programs policy paired (safe_after safe sourcePrefix) (run.steps n)
    exact (Nat.not_lt_of_ge (minimum (n + 1))) (less (fair n 1 active))
  obtain ⟨t, s, pt, ps, targetAt, rfl, phase, scripts, _, _⟩ := paired
  have values : pt = .inr (.val []) ∧ ps = .inr (.val []) := by
    cases scripts with
    | done => exact ⟨rfl, rfl⟩
    | write => exact (stop (by rw [targetAt]; exact ⟨_, rfl⟩)).elim
    | bind => exact (stop (by rw [targetAt]; exact ⟨_, rfl⟩)).elim
  obtain ⟨rfl, rfl⟩ := values
  have suffix : Concurrent.FairDiverges (Activation.Step m.targetProgram)
      (layout t (some (.val []))) := by
    refine ⟨⟨fun k => run.pool (n + k), fun k => run.schedule (n + k), targetAt,
      fun k => run.steps (n + k), fun k => run.nonempty (n + k)⟩, ?_⟩
    intro k i active
    exact fair (n + k) i active
  have mainT := move_fair (some (.val [])) none suffix
  have mainSafe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (runtimePool s) :=
    move_safe (some (.val [])) none (safe_after safe sourcePrefix)
  have mainS := singleton_fair programs phase mainSafe mainT
  exact prepend sourcePrefix (move_fair none (some (.val [])) mainS)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Fair
