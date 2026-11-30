module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open PhaseScheduler (Model Slot PostExit runtimePool)
open PhaseScheduler.Peer (Keeps Unprotected)
open Concurrent (LocalSteps PoolSafe Reducible)
open OpenCall (overwrite)

/-- The selected caller's step and footprint on shared state. Peer
scheduling and all slot updates are supplied by the pool adapter. -/
structure Caller (m : Model) (phase : Slot → Slot → Prop) : Prop where
  progress : ∀ {t s : Slot} {e : Source.Expr}, phase t s → t.1 = .inl e →
    PoolSafe (Activation.Step m.sourceProgram) (runtimePool s) → Reducible (Activation.Step m.targetProgram) t.2 e
  step : ∀ {t s : Slot} {e : Source.Expr} {next : Thread} {t' : Sparse.State},
    phase t s → t.1 = .inl e → PoolSafe (Activation.Step m.sourceProgram) (runtimePool s) →
    Activation.Step m.targetProgram t.2 e next t' →
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      phase (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      ∀ p, PhaseScheduler.Peer.Policy m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s'
  overwrite : ∀ {t s : Slot} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar},
    PhaseScheduler.Peer.Policy m p → m.scalarRel v w →
    t.2.heap p.location = some oldT → s.2.heap p.location = some oldS → phase t s →
    phase (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w)
  returned : ∀ {t s : Slot} {value : Source.Result}, phase t s → t.1 = .inr value →
    value = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2

/-- Match caller reductions directly in the physical no-fork runtime.
The source readiness is supplied at the selected slot. The adapter supplies
`peerSite` from membership in the actual fixed footprint. -/
structure PhysicalCallerFor (m : Model) (phase : Slot → Slot → Prop) (ready : Slot → Prop)
    (peerSite : Sparse.Place → Prop) : Prop where
  progress : ∀ {t s : Slot} {e : Source.Expr}, phase t s → t.1 = .inl e →
    ready s → Reducible (Scheduled.Step m.targetProgram) t.2 e
  step : ∀ {t s : Slot} {e : Source.Expr} {next : Thread} {t' : Sparse.State},
    phase t s → t.1 = .inl e → ready s →
    Scheduled.Step m.targetProgram t.2 e next t' →
    ∃ n peer s', LocalSteps (Scheduled.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      phase (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      ∀ p, peerSite p → PhaseScheduler.Peer.Policy m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s'
  overwrite : ∀ {t s : Slot} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar},
    peerSite p → PhaseScheduler.Peer.Policy m p → m.scalarRel v w →
    t.2.heap p.location = some oldT → s.2.heap p.location = some oldS → phase t s →
    phase (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w)
  returned : ∀ {t s : Slot} {value : Source.Result}, phase t s → t.1 = .inr value →
    value = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2

abbrev PhysicalCaller (m : Model) (phase : Slot → Slot → Prop) (ready : Slot → Prop) :=
  PhysicalCallerFor m phase ready (fun _ => True)

/-- A post-entry source syntax invariant for the physical runtime. Its
reducibility direction is needed to derive singleton caller safety. -/
structure Admission (m : Model) (grammar : Pool → Prop) : Prop where
  entry : ∀ {footprints : List Footprint} {t s : Pool},
    s.threads[0]? = some (PhaseScheduler.entryS m s.state).1 →
    Frames m.scalarRel footprints t s → grammar s
  closes : ∀ {s s' : Pool} {schedule : List Nat}, grammar s →
    Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) s schedule s' → grammar s'
  restrictSafe : ∀ {s : Pool}, grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s →
    PoolSafe (Activation.Step m.sourceProgram) s

/-- A fixed-slot peer interpreter. Each actual peer step consumes a source
step. Stable permits and effects let the scheduler preserve the caller and
every unselected footprint. -/
structure PeerMachine (m : Model) (peerRel : Footprint → Thread → Thread → Prop) : Prop where
  progress : ∀ {footprint : Footprint} {s : Sparse.State} {e : Source.Expr} {peer : Thread},
    Permits footprint s → peerRel footprint (.inl e) peer → Reducible (Scheduled.Step m.targetProgram) s e
  step : ∀ {footprint : Footprint} {t s t' : Sparse.State} {e : Source.Expr} {source next : Thread},
    peerRel footprint (.inl e) source → Permits footprint t → Permits footprint s →
    Scheduled.Step m.targetProgram t e next t' →
    ∃ nextS s', LocalSteps (Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ PeerEffect m.scalarRel footprint t s t' s'
  returned : ∀ {footprint : Footprint} {v : Source.Result} {peer : Thread},
    peerRel footprint (.inr v) peer → v = .val [] ∧ peer = .inr (.val [])

/-- The source grammar supplies the selected caller readiness needed by the
local proof. Peers have their own admission proof. -/
structure CallerAdmissionFor (m : Model) (peerRel : Footprint → Thread → Thread → Prop)
    (grammar : Pool → Prop) (ready : Slot → Prop) : Prop where
  entry : ∀ {footprints : List Footprint} {t s : Pool},
    s.threads[0]? = some (PhaseScheduler.entryS m s.state).1 →
    FramesFor peerRel footprints t s → grammar s
  closes : ∀ {s s' : Pool} {schedule : List Nat}, grammar s →
    Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) s schedule s' → grammar s'
  callerSafe : ∀ {s : Pool} {thread : Thread}, grammar s →
    PoolSafe (Scheduled.Step m.sourceProgram) s → s.threads[0]? = some thread →
    ready (thread, s.state)

/-- Admission for callers that use the existing Activation safety projection. -/
abbrev CallerAdmission (m : Model) (peerRel : Footprint → Thread → Thread → Prop) (grammar : Pool → Prop) :=
  CallerAdmissionFor m peerRel grammar (fun s => PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
