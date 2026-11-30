module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

theorem main_step {m : Model} {p : Sparse.Place} {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (programs : RelatedPrograms m) (policy : Policy m p) (phase : Phase m t s)
    (targetPermit : StablePermit p t.2) (sourcePermit : StablePermit p s.2)
    (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      Keeps p t.2 t' ∧ Keeps p s.2 s' ∧ StablePermit p t' ∧ StablePermit p s' := by
  obtain ⟨n, matched, s', run, after, rank, effects⟩ :=
    phase_step_effect programs phase running sourceReady step
  obtain ⟨keptT, keptS⟩ := effects p policy targetPermit.unprotected sourcePermit.unprotected
  exact ⟨n, matched, s', run, after, rank, keptT, keptS, preserve keptT targetPermit, preserve keptS sourcePermit⟩

private theorem unprotected_of_tree {p : Sparse.Place} {before after : Sparse.State}
    (unprotected : Unprotected p before) (tree : after.blocks = before.blocks) : Unprotected p after := by
  intro tree' found
  exact unprotected tree' (tree ▸ found)

theorem match_pool_step {m : Model} {p : Sparse.Place} {target source target' : Pool} {i : Nat}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (step : Concurrent.PoolStep (Activation.Step m.targetProgram) target i target') :
    ∃ n source', Concurrent.PoolSteps (Activation.Step m.sourceProgram) source (List.replicate n i) source' ∧
      StablePools m p target' source' ∧
      (n = 0 → (target'.threads.map Callee.rank).sum < (target.threads.map Callee.rank).sum) ∧
      peerRank target' ≤ peerRank target ∧ (i = 1 → peerRank target' < peerRank target) := by
  obtain ⟨t, s, peerT, peerS, rfl, rfl, phase, scripts, targetPermit, sourcePermit⟩ := related
  cases step with
  | @run e next t' lookup edge =>
    cases i with
    | zero =>
      have main := Option.some.inj lookup
      have ready {es} (eq : s.1 = .inl es) :
          Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es :=
        safe .refl (i := 0) (congrArg some eq)
      obtain ⟨n, sourceNext, s', run, phase', rank, _, _, allowedT, allowedS⟩ :=
        main_step programs policy phase targetPermit sourcePermit main ready edge
      refine ⟨n, _, run.toPool (pool := pool s peerS) (i := 0) rfl,
        ⟨(next, t'), (sourceNext, s'), peerT, peerS, rfl, rfl, phase', scripts, allowedT, allowedS⟩, ?_, Nat.le_refl _, nofun⟩
      intro stutter
      simpa [pool, Concurrent.Pool.replace] using Nat.add_lt_add_right (rank stutter) (Callee.rank peerT)
    | succ i =>
      cases i with
      | zero =>
        have atPeer := Option.some.inj lookup
        subst peerT
        obtain ⟨peerS', s', run, related', phase', permitT, permitS, rank, _, treeT, treeS, _, _⟩ :=
          Peer.match_step policy.toSeparate targetPermit.toPermit sourcePermit.toPermit phase scripts edge
        refine ⟨1, _, run.toPool (pool := pool s peerS) (i := 1) rfl,
          ⟨(t.1, t'), (s.1, s'), next, peerS', rfl, rfl, phase', related', ?_, ?_⟩, nofun, ?_, ?_⟩
        · exact ⟨permitT, unprotected_of_tree targetPermit.unprotected treeT⟩
        · exact ⟨permitS, unprotected_of_tree sourcePermit.unprotected treeS⟩
        · exact Nat.le_of_lt rank
        · intro _
          exact rank
      | succ i => simp [pool] at lookup

theorem pool_progress {m : Model} {p : Sparse.Place} {target source : Pool} {i : Nat} {e : Source.Expr}
    (programs : RelatedPrograms m) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (lookup : target.threads[i]? = some (.inl e)) :
    Concurrent.Reducible (Activation.Step m.targetProgram) target.state e := by
  obtain ⟨t, s, peerT, peerS, rfl, rfl, phase, scripts, targetPermit, _⟩ := related
  cases i with
  | zero =>
    apply PhaseScheduler.phase_progress programs phase (Option.some.inj lookup)
    intro es eq
    exact safe .refl (i := 0) (congrArg some eq)
  | succ i =>
    cases i with
    | zero =>
      have eq : peerT = .inl e := Option.some.inj lookup
      subst peerT
      exact Peer.progress targetPermit.toPermit scripts
    | succ i => simp [pool] at lookup

theorem append_runs {program : OpenCall.Program} {a b c : Pool} {xs ys : List Nat}
    (first : Concurrent.PoolSteps (Activation.Step program) a xs b)
    (second : Concurrent.PoolSteps (Activation.Step program) b ys c) :
    Concurrent.PoolSteps (Activation.Step program) a (xs ++ ys) c := by
  induction first with
  | refl => exact second
  | cons edge _ ih => exact .cons edge (ih second)

theorem safe_after {program : OpenCall.Program} {a b : Pool} {schedule : List Nat}
    (safe : Concurrent.PoolSafe (Activation.Step program) a)
    (run : Concurrent.PoolSteps (Activation.Step program) a schedule b) :
    Concurrent.PoolSafe (Activation.Step program) b := by
  intro _ _ after _ _ lookup
  exact safe (append_runs run after) lookup

theorem match_pool_steps {m : Model} {p : Sparse.Place} {target source target' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (run : Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule target') :
    ∃ schedule' source', Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' source' ∧
      StablePools m p target' source' ∧
      peerRank target' ≤ peerRank target ∧ (1 ∈ schedule → peerRank target' < peerRank target) := by
  induction run generalizing source with
  | refl => exact ⟨[], source, .refl, related, Nat.le_refl _, nofun⟩
  | cons first _ ih =>
    obtain ⟨n, middle, matched, paired, _, rank, selected⟩ := match_pool_step programs policy related safe first
    obtain ⟨schedule', source', tail, final, tailRank, earlier⟩ := ih paired (safe_after safe matched)
    refine ⟨_, source', append_runs matched tail, final, Nat.le_trans tailRank rank, ?_⟩
    intro chosen
    rcases List.mem_cons.mp chosen with first | later
    · exact Nat.lt_of_le_of_lt tailRank (selected first.symm)
    · exact Nat.lt_of_lt_of_le (earlier later) rank

theorem finite_adequacy {m : Model} {p : Sparse.Place} {target source : Pool}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source) :
    Concurrent.PoolSafe (Activation.Step m.targetProgram) target ∧
      (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
        Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule last →
        last.threads[0]? = some (.inr v) →
        ∃ schedule' sourceLast,
          Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' sourceLast ∧
          sourceLast.threads[0]? = some (.inr (.val [])) ∧
          Observe m (v, last.state) (.val [], sourceLast.state)) := by
  constructor
  · intro schedule last run i e lookup
    obtain ⟨_, _, matchRun, final, _⟩ := match_pool_steps programs policy related safe run
    exact pool_progress programs final (safe_after safe matchRun) lookup
  · intro schedule last v run observed
    obtain ⟨schedule', _, matchRun, final, _⟩ := match_pool_steps programs policy related safe run
    obtain ⟨t, s, pt, ps, rfl, rfl, phase, _, _, _⟩ := final
    obtain ⟨empty, sourceReturned, finalState⟩ := return_inv phase (Option.some.inj observed)
    exact ⟨schedule', pool s ps, matchRun, congrArg some sourceReturned, empty, rfl, finalState⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
