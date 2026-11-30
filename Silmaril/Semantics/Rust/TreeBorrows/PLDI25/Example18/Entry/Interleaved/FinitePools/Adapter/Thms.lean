module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Main
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open PhaseScheduler (Model Slot RelatedPrograms runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes physicalRank)
open Concurrent (PoolStep PoolSteps PoolSafe)

/-- The existing finite store scripts as a checked local peer machine. -/
theorem finite_machine {m : Model} : PeerMachine m (PeerRelated m.scalarRel) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.finite_peer

/-- A paired peer effect updates its own permits and preserves every
other slot's byte and tree under the current block policy. -/
theorem frame_peer_effect {m : Model} {peerRel : Footprint → Thread → Thread → Prop}
    {fs : List Footprint} {t s : Example18.Pool} {j : Nat} {footprint : Footprint}
    {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (frames : FramesFor peerRel fs t s) (policy : Policy m fs) (atPlace : fs[j]? = some footprint)
    (next : peerRel footprint nextT nextS) (effect : PeerEffect m.scalarRel footprint t.state s.state stateT stateS) :
    FramesFor peerRel fs (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) ∧
      KeepsOthers fs (j + 1) t s (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.frame_peer_effect
    frames policy atPlace next effect

/-- Replay every singleton selection at its chosen original pool index. -/
theorem replay_slot {step : OpenCall.LeafStep} {a last : Example18.Pool} {i : Nat}
    {thread : Thread} {schedule : List Nat} (lookup : a.threads[i]? = some thread)
    (run : PoolSteps step (runtimePool (thread, a.state)) schedule last) :
    ∃ next, last.threads = [next] ∧
      PoolSteps step a (List.replicate schedule.length i) (a.replace i next last.state) ∧
      (a.replace i next last.state).threads[i]? = some next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.replay_slot lookup run

/-- Safety of the physical pool supplies singleton safety at each selected slot by replay. -/
theorem project_safe {step : OpenCall.LeafStep} {a : Example18.Pool} {i : Nat} {thread : Thread}
    (lookup : a.threads[i]? = some thread) (safe : PoolSafe step a) :
    PoolSafe step (runtimePool (thread, a.state)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.project_safe lookup safe

/-- Project safety after any actual finite schedule in the original pool. -/
theorem project_reached_safe {step : OpenCall.LeafStep} {initial reached : Example18.Pool}
    {schedule : List Nat} {i : Nat} {thread : Thread}
    (run : PoolSteps step initial schedule reached) (safe : PoolSafe step initial)
    (lookup : reached.threads[i]? = some thread) :
    PoolSafe step (runtimePool (thread, reached.state)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.project_reached_safe run safe lookup

/-- A selected physical step preserves every other thread and every unselected peer frame. -/
theorem match_stepFor {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (programs : RelatedPrograms m) (caller : Caller m phase) (policy : Policy m footprints)
    (related : RelatedFor m phase footprints t s) (stepSafe : PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      RelatedFor m phase footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.match_step_of_grammar
    programs caller policy related (fun _ => stepSafe) step

/-- The selected return uses the original slots and shared states. -/
theorem returnsFor {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (caller : Caller m phase) (related : RelatedFor m phase footprints t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.returns caller.returned related found

/-- The fixed-pool scheduler accepts any number of listed peers. The
per-slot rank is that of the original physical target expression. -/
@[expose] def simulationPhysicalFor (m : Model) (peerRel : Footprint → Thread → Thread → Prop) (phase : Slot → Slot → Prop) (grammar : Example18.Pool → Prop)
    (footprints : List Footprint)
    {ready : Slot → Prop} (peers : PeerMachine m peerRel) (admission : CallerAdmissionFor m peerRel grammar ready)
    {peerSite : Sparse.Place → Prop} (caller : PhysicalCallerFor m phase ready peerSite)
    (policy : Policy m footprints)
    (permitted : ∀ {j : Nat} {footprint : Footprint} {p : Sparse.Place},
      footprints[j]? = some footprint → p ∈ footprint → peerSite p) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) where
  related := RelatedUsing m peerRel phase grammar footprints
  rank t _ i := physicalRank t i
  length := by
    intro _ _ h
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.lengthUsing h
  progress := by
    intro _ _ _ _ h safe found
    exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.progressPhysical peers admission caller h (fun _ => safe) found
  matchStep := by
    intro _ _ _ i related safe edge
    obtain ⟨n, last, run, after, keep, rank⟩ :=
      Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.match_stepPhysical
        peers admission caller policy permitted related (fun _ => safe) edge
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
    obtain ⟨_, same, observed⟩ :=
      Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.returnsUsing
        peers caller.returned related foundT
    rw [foundS] at same
    cases same
    exact observed
  finish := by
    intro _ _ _ _ _ related _ foundT foundS
    obtain ⟨_, done, _⟩ :=
      Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.returnsUsing
        peers caller.returned related foundT
    rw [foundS] at done
    cases done

@[expose] def simulationPhysical (m : Model) (peerRel : Footprint → Thread → Thread → Prop) (phase : Slot → Slot → Prop) (grammar : Example18.Pool → Prop)
    (footprints : List Footprint)
    {ready : Slot → Prop} (peers : PeerMachine m peerRel) (admission : CallerAdmissionFor m peerRel grammar ready)
    (caller : PhysicalCaller m phase ready) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysicalFor m peerRel phase grammar footprints peers admission caller policy (fun _ _ => trivial)

/-- The fixed-pool scheduler accepts any number of listed peers. The
per-slot rank is that of the original physical target expression. -/
@[expose] def simulationUsing (m : Model) (peerRel : Footprint → Thread → Thread → Prop) (phase : Slot → Slot → Prop) (grammar : Example18.Pool → Prop)
    (footprints : List Footprint)
    (peers : PeerMachine m peerRel) (admission : CallerAdmission m peerRel grammar) (caller : Caller m phase) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysical m peerRel phase grammar footprints peers admission
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.lift_caller caller) policy

/-- The fixed-pool scheduler accepts any number of listed peers. The
per-slot rank is that of the original physical target expression. -/
@[expose] def simulationWith (m : Model) (phase : Slot → Slot → Prop) (grammar : Example18.Pool → Prop)
    (footprints : List Footprint)
    (admission : Admission m grammar) (caller : Caller m phase) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationUsing m (PeerRelated m.scalarRel) phase grammar footprints
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.finite_peer)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.caller_admission admission)
    caller policy

@[expose] def simulationFor (m : Model) (phase : Slot → Slot → Prop) (footprints : List Footprint)
    (programs : RelatedPrograms m) (caller : Caller m phase) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationWith m phase (SourceGrammar m) footprints
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.ordinary_admission programs)
    caller policy

theorem synchronous_returnsFor {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint}
    (programs : RelatedPrograms m) (caller : Caller m phase) (policy : Policy m footprints) :
    (simulationFor m phase footprints programs caller policy).SynchronousReturns := by
  intro _ _ _ _ _ related foundT foundS
  obtain ⟨_, done, _⟩ := returnsFor caller related foundT
  rw [foundS] at done
  cases done

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
