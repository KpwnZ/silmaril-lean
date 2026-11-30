module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open PhaseScheduler (Slot)
open PhaseScheduler.Peer (Keeps StablePermit pool)
open OpenCall (Program overwrite seq)

theorem edge {program : Program} {ref localBlock : Block} {e out : Source.Expr} {s next : Sparse.State}
    (checked : Source.PrimStep (Head program ref localBlock) e s out next []) :
    Scheduled.Step program s e (asThread out) next := by
  obtain ⟨k, redex, reduct, input, output, raw, _⟩ := checked
  exact ⟨out, ⟨k, redex, reduct, input, output, .inl raw⟩, rfl⟩

private theorem run_to_pool {program : Program} {ref localBlock : Block} {n : Nat} {a b : Slot}
    (run : Prefix program ref localBlock n a b) (peer : Thread) :
    Concurrent.PoolSteps (Scheduled.Step program) (pool a peer) (List.replicate n 0) (pool b peer) := by
  induction run with
  | done => exact .refl
  | advance checked _ ih => exact .cons (.run rfl (edge checked)) ih

private theorem split_prefix {program : Program} {ref localBlock : Block}
    {n k : Nat} {a b : Slot} (run : Prefix program ref localBlock n a b) (bound : k ≤ n) :
    ∃ middle, Prefix program ref localBlock k a middle ∧ Prefix program ref localBlock (n - k) middle b := by
  induction k generalizing n a with
  | zero => exact ⟨a, .done, run⟩
  | succ k ih =>
    cases run with
    | done => omega
    | advance checked tail =>
      obtain ⟨middle, head, rest⟩ := ih tail (Nat.le_of_succ_le_succ bound)
      exact ⟨middle, .advance checked head, by simpa only [Nat.add_sub_add_right] using rest⟩

private theorem overwrite_permit {p : Sparse.Place} {s : Sparse.State} (v : Sparse.Scalar)
    (permit : StablePermit p s) : StablePermit p (overwrite s p.location v) :=
  ⟨{ permit.toPermit with allocated := ⟨v, by simp [overwrite]⟩ }, permit.unprotected⟩

/-- The actual compound runtime stores the peer scalar at its original tag. -/
private theorem peer_store {program : Program} {p : Sparse.Place} {s : Sparse.State}
    (v : Sparse.Scalar) (rest : Source.Expr) (permit : StablePermit p s) :
    Scheduled.Step program s (seq (Callee.store p v) rest)
      (.inl (seq (.val [.poison]) rest)) (overwrite s p.location v) := by
  have write := PhaseScheduler.Peer.store_step (program := program) v rest permit.toPermit
  exact (Scheduled.activation_step_iff ⟨_, _, write⟩).mpr write

private theorem append_runs {program : Program} {a b c : Example18.Pool} {xs ys : List Nat}
    (first : Concurrent.PoolSteps (Scheduled.Step program) a xs b)
    (tail : Concurrent.PoolSteps (Scheduled.Step program) b ys c) :
    Concurrent.PoolSteps (Scheduled.Step program) a (xs ++ ys) c :=
  Scheduled.Adequacy.append_steps first tail

theorem commute_store {program : Program} {ref localBlock : Block} {p : Sparse.Place}
    {s next : Sparse.State} {e out : Source.Expr} {v : Sparse.Scalar} {rest : Source.Expr}
    {actualPeer : Thread} {actualState : Sparse.State}
    (otherRef : p.location.1 ≠ ref) (otherCell : p.location.1 ≠ localBlock)
    (permit : StablePermit p s)
    (main : Source.PrimStep (Head program ref localBlock) e s out next [])
    (actual : Scheduled.Step program s (seq (Callee.store p v) rest) actualPeer actualState) :
    actualPeer = .inl (seq (.val [.poison]) rest) ∧ actualState = overwrite s p.location v ∧
    Concurrent.PoolSteps (Scheduled.Step program)
      (pool (.inl e, s) (.inl (seq (Callee.store p v) rest))) [0, 1]
      (pool (asThread out, overwrite next p.location v) actualPeer) ∧
    Concurrent.PoolSteps (Scheduled.Step program)
      (pool (.inl e, s) (.inl (seq (Callee.store p v) rest))) [1, 0]
      (pool (asThread out, overwrite next p.location v) actualPeer) ∧
    StablePermit p (overwrite next p.location v) := by
  have store := PhaseScheduler.Peer.store_step (program := program) v rest permit.toPermit
  have step := (Scheduled.activation_step_iff ⟨_, _, store⟩).mp actual
  obtain ⟨rfl, rfl⟩ := PhaseScheduler.Peer.store_inv permit.toPermit step
  obtain ⟨_, byte⟩ := permit.allocated
  obtain ⟨moved, kept⟩ := Access.prim (value := v) otherRef otherCell byte main
  have nextPermit := PhaseScheduler.Peer.Reciprocal.preserve kept permit
  exact ⟨rfl, rfl,
    .cons (.run rfl (edge main)) (.cons (.run rfl (peer_store v rest nextPermit)) .refl),
    .cons (.run rfl actual) (.cons (.run rfl (edge moved)) .refl), overwrite_permit v nextPermit⟩

theorem insert_store {program : Program} {ref localBlock : Block} {p : Sparse.Place}
    {n k : Nat} {a b : Slot} (v : Sparse.Scalar) (rest : Source.Expr)
    (otherRef : p.location.1 ≠ ref) (otherCell : p.location.1 ≠ localBlock)
    (permit : StablePermit p a.2) (run : Prefix program ref localBlock n a b) (bound : k ≤ n) :
    Concurrent.PoolSteps (Scheduled.Step program)
      (pool a (.inl (seq (Callee.store p v) rest)))
      (List.replicate k 0 ++ [1] ++ List.replicate (n - k) 0)
      (pool (b.1, overwrite b.2 p.location v) (.inl (seq (.val [.poison]) rest))) ∧
    StablePermit p (overwrite b.2 p.location v) ∧
    (overwrite b.2 p.location v).heap p.location = some v := by
  obtain ⟨middle, first, tail⟩ := split_prefix run bound
  obtain ⟨_, byte⟩ := permit.allocated
  have kept := (Access.transport (v := v) otherRef otherCell byte first).2
  have atMiddle := PhaseScheduler.Peer.Reciprocal.preserve kept permit
  obtain ⟨shifted, later⟩ := Access.transport (v := v) otherRef otherCell (kept.heap.trans byte) tail
  have atEnd := PhaseScheduler.Peer.Reciprocal.preserve later atMiddle
  have before := run_to_pool first (.inl (seq (Callee.store p v) rest))
  have afterward := run_to_pool shifted (.inl (seq (.val [.poison]) rest))
  refine ⟨?_, overwrite_permit v atEnd, by simp [overwrite]⟩
  simpa only [List.append_assoc, List.singleton_append] using
    append_runs before (.cons (.run (i := 1) rfl (peer_store v rest atMiddle)) afterward)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool
