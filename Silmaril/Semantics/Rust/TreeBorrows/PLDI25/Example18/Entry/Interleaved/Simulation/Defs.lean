module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Physical.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved

open PhaseScheduler (Phase Slot entryT entryS)
open PhaseScheduler.Peer (Related StablePermit StablePools pool)

/-- The same number of actual caller reductions remains on both sides.
The proposed Reserved endpoints already include the public writes
performed by the peer so far. -/
inductive PrefixPools (m : PhaseScheduler.Model) (p : Sparse.Place) : Nat → Pool → Pool → Prop where
  | pair {n : Nat} {t s : Slot} {atFT atFS : Sparse.State} {peerT peerS : Thread} :
      Prefix m.targetProgram m.loc.1 m.cell.location.1 n t (entryT m atFT) →
      Prefix m.sourceProgram m.loc.1 m.cell.location.1 n s (entryS m atFS) →
      Phase m (entryT m atFT) (entryS m atFS) →
      Related m.scalarRel p peerT peerS →
      StablePermit p t.2 → StablePermit p s.2 →
      PrefixPools m p n (pool t peerT) (pool s peerS)

/-- At the handoff, both running source slots are in the grammar that
lets source safety for Scheduled steps supply Activation readiness. -/
@[expose] def SourceGrammar (m : PhaseScheduler.Model) (source : Pool) : Prop :=
  ∀ {i : Nat} {e : Source.Expr}, source.threads[i]? = some (.inl e) → Scheduled.SourceContinuation m e

/-- A single relation on the physical pools, covering literal entry and
all subsequent phases in the no-fork adapter. -/
@[expose] def RelatedPhysical (m : PhaseScheduler.Model) (p : Sparse.Place) (target source : Pool) : Prop :=
  (∃ n, PrefixPools m p (n + 1) target source) ∨
    StablePools m p target source ∧ SourceGrammar m source

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
