module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Main
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open PhaseScheduler (Model Slot RelatedPrograms)
open PhaseScheduler.Peer (Keeps StablePermit)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes physicalRank MatchesSchedule roundSchedule)
open Concurrent (PoolStep PoolSteps PoolSafe ScheduledRun FairDiverges)

/-- The original one-place peer script embeds at the same thread states. -/
theorem singleton_peer {r : OpenCall.ScalarRel} {p : Sparse.Place} {t s : Thread}
    (script : PhaseScheduler.Peer.Related r p t s) : PeerRelated r [p] t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.singleton_peer script

/-- Replace one selected pair in the original physical pools. Every other thread and peer frame
is retained. -/
theorem update_frames {r : OpenCall.ScalarRel} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (frames : Frames r footprints t s)
    (keep : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint → j + 1 ≠ i →
      ∀ {p : Sparse.Place}, p ∈ footprint → Keeps p t.state stateT ∧ Keeps p s.state stateS)
    (selected : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint → j + 1 = i →
      PeerRelated r footprint nextT nextS ∧ Permits footprint stateT ∧ Permits footprint stateS) :
    Frames r footprints (t.replace i nextT stateT) (s.replace i nextS stateS) ∧
      KeepsOthers footprints i t s (t.replace i nextT stateT) (s.replace i nextS stateS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.update_frames frames keep selected

/-- Invert the actual peer store or poison-discard step and match it in one source step. The
selected state effect is either a related overwrite or identity. -/
theorem peer_step {m : Model} {footprint : Footprint} {t s t' : Sparse.State}
    {e : Source.Expr} {source next : Thread} (script : PeerRelated m.scalarRel footprint (.inl e) source)
    (permitT : Permits footprint t) (permitS : Permits footprint s)
    (step : Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      PeerRelated m.scalarRel footprint next nextS ∧ PeerEffect m.scalarRel footprint t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.peer_step script permitT permitS step

/-- A selected peer keeps the permits for all of its places, even when
the next store selects another block. -/
theorem effect_own {r : OpenCall.ScalarRel} {footprint : Footprint} {t s t' s' : Sparse.State}
    (effect : PeerEffect r footprint t s t' s') (permitT : Permits footprint t) (permitS : Permits footprint s) :
    Permits footprint t' ∧ Permits footprint s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.effect_own effect permitT permitS

/-- An actual selected peer effect preserves any byte and its borrow
tree when that block is disjoint from the selected footprint. -/
theorem effect_other {r : OpenCall.ScalarRel} {footprint : Footprint} {q : Sparse.Place}
    {t s t' s' : Sparse.State} (effect : PeerEffect r footprint t s t' s')
    (apart : ∀ p ∈ footprint, q.location.1 ≠ p.location.1) :
    Keeps q t t' ∧ Keeps q s s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.effect_other effect apart

/-- Invert an actual main entry step, consume the matching source head, and preserve every
admissible peer byte and tree. -/
theorem prefix_main {m : Model} {n : Nat} {e : Source.Expr}
    {t t' : Sparse.State} {s : Slot} {next : Thread}
    (pre : PrefixPair m (n + 1) (.inl e, t) s)
    (step : Scheduled.Step m.targetProgram t e next t') :
    ∃ peer s', Concurrent.LocalSteps (Scheduled.Step m.sourceProgram) 1 s.1 s.2 peer s' ∧
      PrefixPair m n (next, t') (peer, s') ∧
      ∀ p, PhaseScheduler.Peer.Policy m p → StablePermit p t → StablePermit p s.2 →
        Keeps p t t' ∧ Keeps p s.2 s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.prefix_main pre step

/-- Match an actual selected step on the physical pools and report preservation at all
unselected slots. -/
theorem match_step {m : Model} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints t s) (safe : PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      Related m footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.match_step programs policy related safe step

/-- A returned target slot has a matching source return in the same physical slot. -/
theorem returns {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (related : Related m footprints t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.returns related found

/-- The fixed-pool scheduler accepts any number of listed peers. The
per-slot rank is that of the original physical target expression. -/
@[expose] def simulation (m : Model) (footprints : List Footprint)
    (programs : RelatedPrograms m) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) where
  related := Related m footprints
  rank t _ i := physicalRank t i
  length := by
    intro _ _ h
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.length h
  progress := by
    intro _ _ _ _ h safe found
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.progress programs h safe found
  matchStep := by
    intro _ _ _ i related safe edge
    obtain ⟨n, last, run, after, keep, rank⟩ := match_step programs policy related safe edge
    refine ⟨n, last, run, after, ?_⟩
    intro j omitted
    by_cases selected : j = i
    · subst j
      have strict := rank (by simpa using omitted)
      exact ⟨Nat.le_of_lt strict, fun _ => strict⟩
    · have unchanged := (keep.1 j selected).1
      exact ⟨Nat.le_of_eq (by simp [physicalRank, unchanged]), fun eq => (selected eq).elim⟩
  observeResult := by
    intro _ _ _ _ _ related _ foundT foundS
    obtain ⟨_, same, observed⟩ := returns related foundT
    rw [foundS] at same
    cases same
    exact observed
  finish := by
    intro _ _ _ _ _ related _ foundT foundS
    obtain ⟨_, done, _⟩ := returns related foundT
    rw [foundS] at done
    cases done

theorem synchronous_returns {m : Model} {footprints : List Footprint}
    (programs : RelatedPrograms m) (policy : Policy m footprints) :
    (simulation m footprints programs policy).SynchronousReturns := by
  intro _ _ _ _ _ related foundT foundS
  obtain ⟨_, done, _⟩ := returns related foundT
  rw [foundS] at done
  cases done

/-- The same fair-round theorem applies from either phase of the
combined runtime, without shortening or renumbering the pools. -/
theorem match_fair_rounds {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints t s) (safe : PoolSafe (Scheduled.Step m.sourceProgram) s)
    (targetRun : ScheduledRun (Scheduled.Step m.targetProgram) t) (fair : targetRun.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) s, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, Related m footprints (targetRun.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule targetRun.schedule (index n) count) (sourceRun.schedule n) :=
  (simulation m footprints programs policy).matchFairRounds
    (synchronous_returns programs policy) related safe targetRun fair

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
