module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

variable {Expr Value State : Type}
variable {targetStep sourceStep : Step Expr Value State}
variable {observe : Value → Value → Prop}

/-- Infinite target execution yields infinite source execution. Across an empty
source match the sum of the finitely many slot ranks strictly decreases. -/
theorem LocalSimulation.matchDivergence (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.Related target source)
    (safe : PoolSafe sourceStep source) (run : ScheduledRun targetStep target) :
    Nonempty (ScheduledRun sourceStep source) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.match_divergence sim related safe run

/-- The fixed-pool, round-based case of `simulation/adequacy.v:msim_fair_divergence`.
Every active source slot either gets selected in a matching run or can finish
under a framed source-only update once its target peer has returned. -/
theorem LocalSimulation.matchFairDivergence (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (diverges : FairDiverges targetStep target) : FairDiverges sourceStep source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.match_fair_divergence
    sim finish related safe diverges

/-- Closed no-fork pool adequacy in the orientation of `simulation/behavior.v:prog_ref`.
From a safe source, transfer target fair divergence, match main-thread observations
and establish safety under every finite target schedule. -/
theorem LocalSimulation.schedulerAdequacy (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source) :
    (FairDiverges targetStep target → FairDiverges sourceStep source) ∧
    (∀ {schedule : List Nat} {last : Pool Expr Value State} {value : Value},
      PoolSteps targetStep target schedule last → last.threads[0]? = some (.inr value) →
      ∃ schedule' last' value', PoolSteps sourceStep source schedule' last' ∧
        last'.threads[0]? = some (.inr value') ∧ observe value value') ∧
    PoolSafe targetStep target :=
  ⟨sim.matchFairDivergence finish related safe, sim.matchReturn related safe,
    sim.targetSafe related safe⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent
