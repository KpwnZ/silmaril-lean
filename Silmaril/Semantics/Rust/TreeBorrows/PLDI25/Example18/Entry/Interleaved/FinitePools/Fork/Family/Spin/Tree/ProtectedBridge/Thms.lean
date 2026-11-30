module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Bridge

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot runtimePool)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps Unprotected)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent (PoolSafe)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow LiveFrame Local)

/-- The main slot and both shared states survive a selected peer birth.
The relation can carry the live protector, the read frame, and the
parent phase at its projected close state. -/
theorem caller_at_birth {phase : Slot → Slot → Prop} {program : OpenCall.Program}
    {t s t' s' : Pool} {j : Nat} {plan : Family.Plan}
    (caller : AtCaller phase t s) (birth : Family.Birth program (j + 1) plan t s t' s') :
    AtCaller phase t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_at_birth caller birth

/-- Invert the selected fork in the actual target pool and take the
certified source fork at the same peer slot. The footprint split and
slot-zero relation survive, with the child at the fresh physical index. -/
theorem match_certified_birth {m : Model} {phase : Slot → Slot → Prop}
    {fs : List Footprint} {t s t' : Pool} {j : Nat} {plan : Family.Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (cert : Family.Certified m fs j plan t s)
    (length : t.threads.length = s.threads.length) (caller : AtCaller phase t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Family.Birth m.sourceProgram (j + 1) plan t s t' s' ∧ AtCaller phase t' s' ∧
        t'.threads[j + 1]? = some (.inl (seq (.val [.poison]) plan.parentT)) ∧
        s'.threads[j + 1]? = some (.inl (seq (.val [.poison]) plan.parentS)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.match_certified_birth policy cert length caller actual

/-- Replay the caller on its original physical slot. Reachable growing
pool safety projects to ordinary singleton safety once caller replay
endpoints exclude an actual fork at the evaluation focus. -/
theorem project_caller_safe {program : OpenCall.Program} {s : Pool} {thread : Thread}
    (found : s.threads[0]? = some thread) (safe : Finite.Safe program s)
    (ordinary : ReplayNoFork program (thread, s.state)) :
    PoolSafe (Example18.Entry.Scheduled.Step program) (runtimePool (thread, s.state)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.project_caller_safe found safe ordinary

/-- The concrete child close on slot zero preserves every other
physical slot. The close restores the parent world and erases the
child owner and operational protector liveness. -/
theorem close_caller {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {child : CallId} {via : Sparse.NumericTag}
    (held : LiveFrame m borrow reads child via t.state s.state)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (atT : t.threads[0]? = some (.inl (seq (Callee.Read.Scoped.exit child (.pointer borrow.location via)) m.restFT)))
    (atS : s.threads[0]? = some (.inl (seq (Callee.Read.Scoped.exit child (.pointer borrow.location via)) m.restFS))) :
    ∃ t' s', Fork.Step m.targetProgram t 0 [] t' ∧ Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Local m borrow reads) t' s' ∧
      Callee.Read.Scoped.Protected.Released child t'.state s'.state ∧
      (Callee.Read.Scoped.Protected.ChildOwners m borrow.location borrow.old via child).erase child = m.owners ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.close_caller held readApart atT atS

/-- Lift caller progress to an actual non-spawning selection on slot zero. -/
theorem caller_progress {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s : Pool} {e : Source.Expr}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (safe : Finite.Safe m.sourceProgram s)
    (ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state))
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_progress machine caller safe ordinary running

/-- Lift the checked caller match to the original pools. Any omitted source
selection strictly decreases the physical slot-zero rank. -/
theorem caller_step {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s t' : Pool} {spawned : List Source.Expr}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (safe : Finite.Safe m.sourceProgram s)
    (ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller phase t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, site p → PhaseScheduler.Peer.Policy m p → Unprotected p t.state → Unprotected p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_step machine caller safe ordinary actual

/-- The protected local phases themselves exclude spawning and match each
selected physical caller edge with one actual source edge. The returned
frame facts cover every place outside the protected child block. -/
theorem protected_local_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {eT eS : Source.Expr} {spawned : List Source.Expr}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (atT : t.threads[0]? = some (.inl eT)) (atS : s.threads[0]? = some (.inl eS))
    (phase : Local m borrow reads (.inl eT, t.state) (.inl eS, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads) t' s' ∧
      ∀ p, p.location.1 ≠ borrow.location.1 → Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.protected_local_step programs atT atS phase actual

/-- The fixed caller's return clause supplies the observation in the
actual shared states, including the published byte and parent call exit. -/
theorem caller_returns {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s : Pool} {v : Source.Result}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (found : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_returns machine caller found

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
