module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

/-- The peer writes one public byte, in neither of the caller's two
allocations. The original view already treats this byte as public. -/
structure Separate (m : Model) (p : Sparse.Place) : Prop where
  pointerBlock : p.location.1 ≠ m.cell.location.1
  protectedBlock : p.location.1 ≠ m.loc.1
  publicByte : ¬ m.view.privateAt m.owners p.location

/-- The concrete one-byte write must succeed and leave the borrow tree
unchanged. The heap value at the peer's byte is free to change. -/
structure Permit (p : Sparse.Place) (s : Sparse.State) : Prop where
  size : p.size = 1
  allocated : ∃ old, s.heap p.location = some old
  fixedTree : ∃ tree, s.blocks p.location.1 = some tree ∧
    ProtectedWrite.write tree s.calls p = some tree

/-- Related peer scripts overwrite the same allocated public byte with
related scalars. Each write discards poison before the next command. -/
inductive Script (scalarRel : OpenCall.ScalarRel) (p : Sparse.Place) :
    Source.Expr → Source.Expr → Prop where
  | done : Script scalarRel p (.val []) (.val [])
  | write {v w : Sparse.Scalar} {restT restS : Source.Expr} :
      scalarRel v w → Script scalarRel p restT restS →
      Script scalarRel p (OpenCall.seq (Callee.store p v) restT) (OpenCall.seq (Callee.store p w) restS)

inductive Related (scalarRel : OpenCall.ScalarRel) (p : Sparse.Place) : Thread → Thread → Prop where
  | done : Related scalarRel p (.inr (.val [])) (.inr (.val []))
  | write {v w : Sparse.Scalar} {restT restS : Source.Expr} :
      scalarRel v w → Script scalarRel p restT restS →
      Related scalarRel p (.inl (OpenCall.seq (Callee.store p v) restT))
        (.inl (OpenCall.seq (Callee.store p w) restS))
  | bind {restT restS : Source.Expr} :
      Script scalarRel p restT restS →
      Related scalarRel p (.inl (OpenCall.seq (.val [.poison]) restT))
        (.inl (OpenCall.seq (.val [.poison]) restS))

@[expose] def pool (main : Slot) (peer : Thread) : Pool :=
  ⟨[main.1, peer], main.2⟩

/-- Slot zero carries the Example 18 phase in shared state. Slot one
executes the peer script over its own allocated public byte. -/
@[expose] def RelatedPools (m : Model) (p : Sparse.Place) (target source : Pool) : Prop :=
  ∃ t s peerT peerS, target = pool t peerT ∧ source = pool s peerS ∧
    Phase m t s ∧ Related m.scalarRel p peerT peerS ∧ Permit p t.2 ∧ Permit p s.2

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
