module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

open Concurrent

variable {Expr Value State : Type}
variable {targetStep sourceStep : Step Expr Value State}
variable {observe : Nat → Pool Expr Value State → Value → Pool Expr Value State → Value → Prop}

/-- Match the exact target selection order while preserving the pool relation
and the rank inequalities at every omitted source index. -/
theorem PoolSimulation.matchSteps (sim : PoolSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {is : List Nat}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target is last) :
    ∃ js last', PoolSteps sourceStep source js last' ∧ sim.related last last' ∧ MatchesSchedule is js ∧
      ∀ j, j ∉ js → sim.rank last last' j ≤ sim.rank target source j ∧
        (j ∈ is → sim.rank last last' j < sim.rank target source j) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.matchSteps sim related safe run

/-- Source safety supplies target readiness after any finite schedule. -/
theorem PoolSimulation.targetSafe (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State}
    (related : sim.related target source) (safe : PoolSafe sourceStep source) :
    PoolSafe targetStep target :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.targetSafe sim related safe

/-- Match a return at any selected index. The matched schedule is followed
by an optional source-only run at that index and the observation uses the
final physical pools. -/
theorem PoolSimulation.matchReturn (sim : PoolSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {is : List Nat} {i : Nat} {v : Value}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target is last) (result : last.threads[i]? = some (.inr v)) :
    ∃ js n last' w, MatchesSchedule is js ∧
      PoolSteps sourceStep source (js ++ List.replicate n i) last' ∧
      sim.related last last' ∧ last'.threads[i]? = some (.inr w) ∧ observe i last v last' w :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.matchReturn sim related safe run result

/-- An infinite target schedule cannot be matched only by stutters. -/
theorem PoolSimulation.matchDivergence (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.related target source)
    (safe : PoolSafe sourceStep source) (run : ScheduledRun targetStep target) :
    Nonempty (ScheduledRun sourceStep source) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.match_divergence sim related safe run

/-- Transfer the fair-round property without projecting away any slot. -/
theorem PoolSimulation.matchFairDivergence (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (diverges : FairDiverges targetStep target) : FairDiverges sourceStep source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.match_fair_divergence sim related safe diverges

/-- With synchronous returns, each fair source round matches a nonempty
contiguous interval of target rounds. The intervals start at zero, preserve
the related physical endpoints, and consume the target rounds in order. -/
theorem PoolSimulation.matchFairRounds (sim : PoolSimulation targetStep sourceStep observe)
    (sync : sim.SynchronousReturns) {target source : Pool Expr Value State}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (targetRun : ScheduledRun targetStep target) (fair : targetRun.Fair) :
    ∃ sourceRun : ScheduledRun sourceStep source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, sim.related (targetRun.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule targetRun.schedule (index n) count) (sourceRun.schedule n) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.match_aligned_fair sim sync related safe targetRun fair

/-- An unchanged #6249 local simulation and its framed finish discharge
all pool-level obligations with the same relation and selected-slot rank. -/
@[expose] def ofLocalSimulation {observe : Value → Value → Prop}
    (sim : LocalSimulation targetStep sourceStep observe) (finish : sim.FramedFinish) :
    PoolSimulation targetStep sourceStep (fun _ _ v _ w => observe v w) where
  related := sim.Related
  rank := localRank sim
  length := fun related => related.2.1
  progress := by
    intro _ _ _ _ related safe lookup
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local.progress sim related safe lookup
  matchStep := by
    intro _ _ _ _ related safe step
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local.matchStep sim related safe step
  observeResult := by
    intro _ _ _ _ _ related safe lookupT lookupS
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local.observeResult sim related safe lookupT lookupS
  finish := by
    intro _ _ _ _ _ related safe lookupT lookupS
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Local.finish sim finish related safe lookupT lookupS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
