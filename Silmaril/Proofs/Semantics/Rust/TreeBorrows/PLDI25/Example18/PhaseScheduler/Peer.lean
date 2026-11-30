module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
open OpenCall (Program overwrite seq)

theorem store_step {program : Program} {p : Sparse.Place} {s : Sparse.State}
    (v : Sparse.Scalar) (rest : Source.Expr) (permit : Permit p s) :
    Activation.Step program s (seq (Callee.store p v) rest)
      (.inl (seq (.val [.poison]) rest)) (overwrite s p.location v) := by
  obtain ⟨_, heap⟩ := permit.allocated
  obtain ⟨_, tree, access⟩ := permit.fixedTree
  exact Or.inl ⟨_, ⟨[.letRhs none rest], _, _, rfl, rfl, OpenCall.fixed_write permit.size heap tree access⟩, rfl⟩

private theorem unchanged_blocks {blocks : Sparse.Blocks} {b : Block} {tree : Sparse.Tree}
    (lookup : blocks b = some tree) : replaceBlock blocks b tree = blocks := by
  funext k
  by_cases eq : k = b <;> simp [replaceBlock, eq, lookup]

theorem store_inv {program : Program} {p : Sparse.Place} {s s' : Sparse.State}
    {v : Sparse.Scalar} {rest : Source.Expr} {next : Thread} (permit : Permit p s)
    (step : Activation.Step program s (seq (Callee.store p v) rest) next s') :
    next = .inl (seq (.val [.poison]) rest) ∧ s' = overwrite s p.location v := by
  obtain ⟨rfl, _, _, found, write, rfl⟩ := Steps.write_step_inv step
  obtain ⟨_, tree, fixed⟩ := permit.fixedTree
  rw [found] at tree
  cases tree
  rw [write] at fixed
  cases fixed
  exact ⟨rfl, by rw [unchanged_blocks found]; rfl⟩

private theorem permit_overwrite {p : Sparse.Place} {s : Sparse.State} (v : Sparse.Scalar)
    (permit : Permit p s) : Permit p (overwrite s p.location v) :=
  { permit with allocated := ⟨v, by simp [overwrite]⟩ }

theorem progress {program : Program} {p : Sparse.Place} {s : Sparse.State} {e : Source.Expr}
    {peer : Thread} {scalarRel : OpenCall.ScalarRel} (permit : Permit p s)
    (related : Related scalarRel p (.inl e) peer) :
    Concurrent.Reducible (Activation.Step program) s e := by
  cases related with
  | write => exact ⟨_, _, store_step _ _ permit⟩
  | bind => exact ⟨_, _, Steps.let_step _ _⟩

theorem match_step {m : Model} {p : Sparse.Place} {t s : Slot}
    {e : Source.Expr} {peer next : Thread} {t' : Sparse.State}
    (sep : Separate m p) (targetPermit : Permit p t.2) (sourcePermit : Permit p s.2)
    (phase : Phase m t s) (related : Related m.scalarRel p (.inl e) peer)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ peer' s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) 1 peer s.2 peer' s' ∧
      Related m.scalarRel p next peer' ∧ Phase m (t.1, t') (s.1, s') ∧
      Permit p t' ∧ Permit p s' ∧ Callee.rank next < Callee.rank (.inl e) ∧
      (∀ l, l ≠ p.location → t'.heap l = t.2.heap l ∧ s'.heap l = s.2.heap l) ∧
      t'.blocks = t.2.blocks ∧ s'.blocks = s.2.blocks ∧ t'.calls = t.2.calls ∧ s'.calls = s.2.calls := by
  cases related with
  | @write v w _ restS values rest =>
    obtain ⟨rfl, rfl⟩ := store_inv targetPermit step
    obtain ⟨_, allocatedT⟩ := targetPermit.allocated
    obtain ⟨_, allocatedS⟩ := sourcePermit.allocated
    refine ⟨_, _, .cons (store_step w restS sourcePermit) .refl, .bind rest,
      overwrite_phase sep values allocatedT allocatedS phase, permit_overwrite v targetPermit,
      permit_overwrite w sourcePermit, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp [Callee.rank, Callee.exprRank, Callee.store, seq]
    · intro l ne
      simp [overwrite, ne]
  | bind code =>
    obtain ⟨rfl, rfl⟩ := Steps.let_step_inv step
    refine ⟨_, _, .cons (Steps.let_step _ _) .refl, ?_, phase, targetPermit, sourcePermit,
      ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    · cases code with
      | done => exact .done
      | write values rest => exact .write values rest
    · cases code <;> simp [asThread, Callee.rank, Callee.exprRank, seq, Callee.store, Expr.toResult]

theorem pool_progress {m : Model} {p : Sparse.Place} {target source : Pool} {e : Source.Expr}
    (related : RelatedPools m p target source) (running : target.threads[1]? = some (.inl e)) :
    ∃ target', Concurrent.PoolStep (Activation.Step m.targetProgram) target 1 target' := by
  obtain ⟨t, _, peerT, _, rfl, rfl, _, scripts, targetPermit, _⟩ := related
  change some peerT = some (.inl e) at running
  have eq := Option.some.inj running
  subst peerT
  obtain ⟨_, _, edge⟩ := progress (program := m.targetProgram) (s := t.2) targetPermit scripts
  exact ⟨_, .run rfl edge⟩

theorem match_pool_step {m : Model} {p : Sparse.Place} {target source target' : Pool}
    (sep : Separate m p) (related : RelatedPools m p target source)
    (step : Concurrent.PoolStep (Activation.Step m.targetProgram) target 1 target') :
    ∃ source', Concurrent.PoolStep (Activation.Step m.sourceProgram) source 1 source' ∧
      RelatedPools m p target' source' ∧
      target'.threads[0]? = target.threads[0]? ∧ source'.threads[0]? = source.threads[0]? ∧
      (target'.threads.map Callee.rank).sum < (target.threads.map Callee.rank).sum := by
  obtain ⟨t, s, peerT, peerS, rfl, rfl, phase, scripts, targetPermit, sourcePermit⟩ := related
  cases step with
  | @run e next t' lookup edge =>
    change some peerT = some (.inl e) at lookup
    have atPeer := Option.some.inj lookup
    subst peerT
    obtain ⟨peerS', s', matched, related, phase', targetPermit', sourcePermit', rank, _⟩ :=
      match_step sep targetPermit sourcePermit phase scripts edge
    cases matched with
    | cons head tail =>
      cases tail
      refine ⟨_, .run rfl head, ⟨(t.1, t'), (s.1, s'), next, _, rfl, rfl, phase', related,
        targetPermit', sourcePermit'⟩, rfl, rfl, ?_⟩
      simpa [pool, Concurrent.Pool.replace] using Nat.add_lt_add_left rank (Callee.rank t.1)

theorem match_pool_steps {m : Model} {p : Sparse.Place} {target source target' : Pool} {n : Nat}
    (sep : Separate m p) (related : RelatedPools m p target source)
    (steps : Concurrent.PoolSteps (Activation.Step m.targetProgram) target (List.replicate n 1) target') :
    ∃ source', Concurrent.PoolSteps (Activation.Step m.sourceProgram) source (List.replicate n 1) source' ∧
      RelatedPools m p target' source' ∧
      target'.threads[0]? = target.threads[0]? ∧ source'.threads[0]? = source.threads[0]? := by
  induction n generalizing target source with
  | zero =>
    cases steps
    exact ⟨source, .refl, related, rfl, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ] at steps
    cases steps with
    | cons edge tail =>
      obtain ⟨middle, first, related', mainT, mainS, _⟩ := match_pool_step sep related edge
      obtain ⟨source', rest, related'', finalT, finalS⟩ := ih related' tail
      exact ⟨source', .cons first rest, related'', finalT.trans mainT, finalS.trans mainS⟩

theorem returned {m : Model} {p : Sparse.Place} {target source : Pool} {v : Source.Result}
    (related : RelatedPools m p target source) (result : target.threads[1]? = some (.inr v)) :
    v = .val [] ∧ source.threads[1]? = some (.inr (.val [])) := by
  obtain ⟨_, _, pt, _, rfl, rfl, _, scripts, _, _⟩ := related
  change some pt = some (.inr v) at result
  have same := Option.some.inj result
  subst pt
  cases scripts
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
