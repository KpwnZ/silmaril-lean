module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Pool
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Adequacy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

theorem adequacy_of_packed {m : Model} {target source : Slot}
    (sim : Concurrent.LocalSimulation (PackedStep m.targetProgram) (PackedStep m.sourceProgram) (Observe m))
    (finish : sim.FramedFinish)
    (related : sim.Related (packedPool target) (packedPool source))
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (runtimePool source)) :
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) (runtimePool target) →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) (runtimePool source)) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) (runtimePool target) schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ schedule' sourceLast,
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) (runtimePool source) schedule' sourceLast ∧
        sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) (runtimePool target) := by
  obtain ⟨divergence, observe, targetSafe⟩ :=
    sim.schedulerAdequacy finish related (Pool.pack_safe safe)
  refine ⟨fun fair => Pool.unpack_fair (divergence (Pool.pack_fair fair)), ?_, Pool.unpack_safe targetSafe⟩
  intro schedule last value run returned
  obtain ⟨after, rfl, packed⟩ := Pool.pack_steps run
  have same : after.1 = .inr value := by simpa [runtimePool] using returned
  obtain ⟨thread, state⟩ := after
  change thread = .inr value at same
  subst thread
  obtain ⟨schedule', sourceLast, v', sourceRun, valueAt, observed⟩ := observe packed (value := (value, state)) rfl
  obtain ⟨afterS, rfl, original⟩ := Pool.unpack_steps sourceRun
  have finish : pack afterS = .inr v' := by simpa [packedPool] using valueAt
  have afterEq : afterS = (.inr v'.1, v'.2) := by rw [← Pool.unpack_pack afterS, finish]; rfl
  subst afterS
  exact ⟨schedule', _, original, by simp [runtimePool, observed.2.1], observed.1, rfl, observed.2.2⟩

theorem scheduler_adequacy {m : Model} {t s : Sparse.State}
    (programs : RelatedPrograms m)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
      m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (runtimePool (entryS m s))) :
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) (runtimePool (entryT m t)) →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) (runtimePool (entryS m s))) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) (runtimePool (entryT m t)) schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ schedule' sourceLast,
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) schedule' sourceLast ∧
        sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) (runtimePool (entryT m t)) := by
  have first : Phase m (entryT m t) (entryS m s) := .reserved (.call programs.argsF) world site
  let sim := simulation m programs
  have related : sim.Related (packedPool (entryT m t)) (packedPool (entryS m s)) := by
    refine ⟨rfl, rfl, ?_⟩
    intro i target source targetAt sourceAt
    cases i with
    | zero =>
      simp only [packedPool, List.getElem?_cons_zero, Option.some.injEq] at targetAt sourceAt
      subst target
      subst source
      exact ⟨rfl, by simpa only [Pool.unpack_pack] using first⟩
    | succ i => simp [packedPool] at targetAt
  exact adequacy_of_packed sim (framed_finish programs) related safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Adequacy
