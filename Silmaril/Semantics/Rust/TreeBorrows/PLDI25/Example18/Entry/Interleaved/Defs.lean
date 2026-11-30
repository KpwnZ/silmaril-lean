module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved

open PhaseScheduler (Slot)

/-- The literal entry heads and the two allocations they can access.
The allocated block is recorded by its actual result place. -/
@[expose] def Within (referent localBlock : Block) (e out : Source.Expr) : Prop :=
  match e with
  | .initCall | .letE _ _ _ => True
  | .alloc 1 => ∃ p, out = .place p ∧ p.location.1 = localBlock
  | .copy (.place p) | .write (.place p) _ => p.location.1 = localBlock
  | .retag (.val [.pointer l _]) _ .mutable false 1 .fnEntry => l.1 = referent
  | _ => False

/-- The original entry reduction with its actual redex restricted to the
literal prefix's two blocks. -/
@[expose] def Head (program : OpenCall.Program) (referent localBlock : Block) : Source.HeadRelation :=
  fun e s out next forks =>
    Allocation.Head program e s out next forks ∧ Within referent localBlock e out

/-- Each step retains its head and evaluation context, so an actual
combined-runtime reduction can be compared to the certified successor. -/
inductive Prefix (program : OpenCall.Program) (referent localBlock : Block) :
    Nat → Slot → Slot → Prop where
  | done {last} : Prefix program referent localBlock 0 last last
  | advance {n e out s next last} :
      Source.PrimStep (Head program referent localBlock) e s out next [] →
      Prefix program referent localBlock n (asThread out, next) last →
      Prefix program referent localBlock (n + 1) (.inl e, s) last

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
