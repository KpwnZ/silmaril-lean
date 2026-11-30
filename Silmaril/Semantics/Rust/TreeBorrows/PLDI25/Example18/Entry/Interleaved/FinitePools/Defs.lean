module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open PhaseScheduler (Model Phase Slot entryT entryS)
open PhaseScheduler.Peer (StablePermit)

/-- Slot zero runs the caller. List index `j` describes physical slot `j + 1`. -/
structure Policy (m : Model) (places : List Sparse.Place) : Prop where
  permit : ∀ {j : Nat} {p : Sparse.Place}, places[j]? = some p → PhaseScheduler.Peer.Policy m p
  disjoint : ∀ {i j : Nat} {p q : Sparse.Place}, places[i]? = some p → places[j]? = some q →
    i ≠ j → p.location.1 ≠ q.location.1

@[expose] def pool (main : Slot) (peers : List Thread) : Pool :=
  ⟨main.1 :: peers, main.2⟩

/-- A peer frame tracks the actual thread at its index and its current
write permit in each of the two shared states. -/
structure Frames (scalarRel : OpenCall.ScalarRel) (places : List Sparse.Place) (target source : Pool) : Prop where
  targetLength : target.threads.length = places.length + 1
  sourceLength : source.threads.length = places.length + 1
  atPeer : ∀ {j : Nat} {p : Sparse.Place}, places[j]? = some p →
    ∃ t s, target.threads[j + 1]? = some t ∧ source.threads[j + 1]? = some s ∧
      PhaseScheduler.Peer.Related scalarRel p t s ∧
      StablePermit p target.state ∧ StablePermit p source.state

inductive PrefixPair (m : Model) : Nat → Slot → Slot → Prop where
  | pair {n t s atFT atFS} :
      Prefix m.targetProgram m.loc.1 m.cell.location.1 n t (entryT m atFT) →
      Prefix m.sourceProgram m.loc.1 m.cell.location.1 n s (entryS m atFS) →
      Phase m (entryT m atFT) (entryS m atFS) →
      PrefixPair m n t s

/-- The caller and each peer are read from the original physical pools. -/
@[expose] def Related (m : Model) (places : List Sparse.Place) (target source : Pool) : Prop :=
  ∃ t s, target.threads[0]? = some t ∧ source.threads[0]? = some s ∧
    Frames m.scalarRel places target source ∧
    ((∃ n, PrefixPair m (n + 1) (t, target.state) (s, source.state)) ∨
      Phase m (t, target.state) (s, source.state) ∧ SourceGrammar m source)

/-- The two state effects of an actual selected peer reduction. -/
inductive PeerEffect (scalarRel : OpenCall.ScalarRel) (p : Sparse.Place) :
    Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop where
  | idle {t s} : PeerEffect scalarRel p t s t s
  | store {t s v w} : scalarRel v w →
      PeerEffect scalarRel p t s (OpenCall.overwrite t p.location v) (OpenCall.overwrite s p.location w)

/-- The local thread and the concrete heap byte and borrow tree at an
unselected peer are preserved at both physical endpoints. -/
@[expose] def KeepsOthers (places : List Sparse.Place) (i : Nat) (t s t' s' : Pool) : Prop :=
  (∀ j, j ≠ i → t'.threads[j]? = t.threads[j]? ∧ s'.threads[j]? = s.threads[j]?) ∧
  ∀ {j : Nat} {p : Sparse.Place}, places[j]? = some p → j + 1 ≠ i →
    PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
