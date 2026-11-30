module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

/-- The peer allocation is also disjoint from every permitted callee write. -/
structure Policy (m : Model) (p : Sparse.Place) : Prop extends Separate m p where
  callees : ∀ q, m.allowed q → p.location.1 ≠ q.location.1

/-- The peer's borrow tree has no protectors whose liveness could change when
the main call ends. There may be several entries with distinct permissions. -/
@[expose] def Unprotected (p : Sparse.Place) (s : Sparse.State) : Prop :=
  ∀ tree, s.blocks p.location.1 = some tree → ∀ item ∈ tree, item.info.protector = none

structure StablePermit (p : Sparse.Place) (s : Sparse.State) : Prop extends Permit p s where
  unprotected : Unprotected p s

/-- The main preserves the peer's actual byte and exact sparse tree. -/
structure Keeps (p : Sparse.Place) (before after : Sparse.State) : Prop where
  heap : after.heap p.location = before.heap p.location
  tree : after.blocks p.location.1 = before.blocks p.location.1

/-- The relation on actual two-slot pools, including the peer's
call-set-independent operational write permit. -/
@[expose] def StablePools (m : Model) (p : Sparse.Place) (target source : Pool) : Prop :=
  ∃ t s peerT peerS, target = pool t peerT ∧ source = pool s peerS ∧
    Phase m t s ∧ Related m.scalarRel p peerT peerS ∧ StablePermit p t.2 ∧ StablePermit p s.2

/-- The rank of the finite script in slot one. -/
@[expose] def peerRank (p : Pool) : Nat :=
  (p.threads[1]?.map Callee.rank).getD 0

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
