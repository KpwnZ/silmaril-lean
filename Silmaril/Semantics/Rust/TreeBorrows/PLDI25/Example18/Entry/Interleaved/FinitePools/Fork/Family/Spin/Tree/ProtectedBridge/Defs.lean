module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open PhaseScheduler (Slot runtimePool)

/-- The physical slot-zero pair, retaining the exact shared states. -/
@[expose] def AtCaller (phase : Slot → Slot → Prop) (t s : Pool) : Prop :=
  ∃ target source, t.threads[0]? = some target ∧ s.threads[0]? = some source ∧
    phase (target, t.state) (source, s.state)

/-- At every endpoint of a singleton caller replay, selection in the
growing runtime can only make an ordinary step. -/
@[expose] def ReplayNoFork (program : OpenCall.Program) (s : Slot) : Prop :=
  ∀ {schedule last}, Concurrent.PoolSteps (Scheduled.Step program) (runtimePool s) schedule last →
    ∀ {e spawned next}, last.threads[0]? = some (.inl e) →
      Fork.Step program (runtimePool (.inl e, last.state)) 0 spawned next → spawned = []

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
