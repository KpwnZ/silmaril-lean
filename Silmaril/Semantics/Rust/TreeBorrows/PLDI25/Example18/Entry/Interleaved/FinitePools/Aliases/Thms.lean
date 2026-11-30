module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Phase
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Effect
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases

open PhaseScheduler (Model Slot RelatedPrograms runtimePool)
open PhaseScheduler.Aliases (Phase Reserved)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule physicalRank)
open PhaseScheduler.Peer (Keeps Unprotected)
open Concurrent (LocalSteps PoolStep PoolSteps PoolSafe ScheduledRun)
open OpenCall (overwrite)

/-- A paired public peer overwrite preserves the ordered aliased Reserved frame. -/
theorem overwrite_reserved {m : Model} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    {t s : Sparse.State} (policy : PhaseScheduler.Peer.Policy m p) (values : m.scalarRel v w)
    (presentT : t.heap p.location = some oldT) (presentS : s.heap p.location = some oldS)
    (before : Reserved m t s) :
    Reserved m (overwrite t p.location v) (overwrite s p.location w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.overwrite_reserved policy values presentT presentS before

/-- An allocated public overwrite outside the caller's two blocks
preserves the ordered aliased Reserved frame. -/
theorem overwrite_reserved_separate {m : Model} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    {t s : Sparse.State} (sep : PhaseScheduler.Peer.Separate m p) (values : m.scalarRel v w)
    (presentT : t.heap p.location = some oldT) (presentS : s.heap p.location = some oldS)
    (before : Reserved m t s) :
    Reserved m (overwrite t p.location v) (overwrite s p.location w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.overwrite_reserved_separate
    sep values presentT presentS before

/-- Match a selected aliased caller step and preserve every admissible peer byte and tree. -/
theorem step_effect {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State} (phase : Phase m t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      ∀ p, PhaseScheduler.Peer.Policy m p → Unprotected p t.2 → Unprotected p s.2 → Keeps p t.2 t' ∧ Keeps p s.2 s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.step_effect programs phase running safe actual

/-- Frame a certified paired peer effect through the literal caller prefix or a later phase. -/
theorem frame_effect {m : Model} {fs : List Footprint} {t s : Example18.Pool} {j : Nat} {f : Footprint}
    {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Aliases.Related m fs t s)
    (atPlace : fs[j]? = some f) (next : PeerRelated m.scalarRel f nextT nextS)
    (effect : PeerEffect m.scalarRel f t.state s.state stateT stateS) :
    Aliases.Related m fs (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) ∧
      KeepsOthers fs (j + 1) t s (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.frame_effect programs policy related atPlace next effect

/-- Match a physical step from either aliased entry or a later phase,
preserving all unselected peer frames. -/
theorem match_step {m : Model} {footprints : List Footprint} {t s t' : Example18.Pool} {i : Nat}
    (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints t s) (safe : PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      Related m footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  match_stepFor programs
    (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.caller programs)
    policy related safe step

/-- The literal entry has certified progress. Source pool safety is used
only after the admitted continuation grammar is available. -/
theorem progress_of_grammar {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {e : Source.Expr} (programs : RelatedPrograms m)
    (related : Related m footprints t s) (safe : SourceGrammar m s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (found : t.threads[i]? = some (.inl e)) :
    Concurrent.Reducible (Scheduled.Step m.targetProgram) t.state e :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.progress_of_grammar
    programs (Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.caller programs)
    related safe found

theorem match_step_of_grammar {m : Model} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints t s) (safe : SourceGrammar m s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      Related m footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.match_step_of_grammar
    programs (Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.caller programs)
    policy related safe step

theorem returns {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (programs : RelatedPrograms m)
    (related : Related m footprints t s) (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  returnsFor (Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.caller programs)
    related found

/-- The original physical pool scheduler with the aliased caller phases. -/
@[expose] def simulation (m : Model) (footprints : List Footprint)
    (programs : RelatedPrograms m) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationFor m (Phase m) footprints programs
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.caller programs) policy

theorem synchronous_returns {m : Model} {footprints : List Footprint}
    (programs : RelatedPrograms m) (policy : Policy m footprints) :
    (simulation m footprints programs policy).SynchronousReturns :=
  synchronous_returnsFor programs (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.caller programs) policy

/-- Whole physical rounds retain active-slot coverage across aliased entry and activation. -/
theorem match_fair_rounds {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints t s) (safe : PoolSafe (Scheduled.Step m.sourceProgram) s)
    (run : ScheduledRun (Scheduled.Step m.targetProgram) t) (fair : run.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) s, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, Related m footprints (run.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n) :=
  (simulation m footprints programs policy).matchFairRounds
    (synchronous_returns programs policy) related safe run fair

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases
