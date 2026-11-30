module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Simulation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule roundSchedule)
open Family (Plans Plan Birth pendingAt remaining consume)

/-- Match an ordinary selection at the same physical index, preserving all unselected frames and pending fork certificates. -/
theorem match_ordinary {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (visible : pendingAt plans i = none) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step m.sourceProgram s i [] s' ∧ Related m site fs plans t' s' ∧ KeepsOthers fs i t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_ordinary
    tables policy rel visible actual

/-- Match a certified birth by one real source fork, retaining the loop slot and its frame. -/
theorem match_birth {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (related : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth m.sourceProgram (j + 1) plan t s t' s' ∧
        Related m site (splitFootprints fs j plan.parent plan.child) (consume plans j) t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_birth
    policy related atPlan actual

/-- Every actual selection consumes exactly one source selection at its physical index. -/
theorem match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (tables : Tables m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (actual : Step m.targetProgram t i spawned t') :
    ∃ fs' plans' s', Finite.Steps m.sourceProgram s [i] s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_step
    tables policy rel actual

/-- Replay the exact physical schedule, including births and recursive peer reductions. -/
theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (tables : Tables m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ fs' plans' s', Finite.Steps m.sourceProgram s schedule s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_steps
    tables policy rel run

/-- Each live slot in every reachable target pool is enabled by its current certificate. -/
theorem target_safe {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s) :
    Finite.Safe m.targetProgram t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.target_safe
    tables policy rel

/-- Use the existing ranked round matcher with actual reachable source safety on the growing pool. -/
theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Fair.Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.match_rounds
    tables policy rel safe target fair

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
