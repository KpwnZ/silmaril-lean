module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

/-- Rank the actual target expression at the selected index. -/
@[expose] def physicalRank (target : Pool) (i : Nat) : Nat :=
  (target.threads[i]?.map Callee.rank).getD 0

/-- Both slots return empty values. The main return also observes the
published byte and call erasure in the actual final shared states. -/
@[expose] def Observes (m : Model) (i : Nat) (target : Pool) (v : Source.Result)
    (source : Pool) (w : Source.Result) : Prop :=
  v = .val [] ∧ w = .val [] ∧ (i = 0 → PostExit m target.state source.state)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
