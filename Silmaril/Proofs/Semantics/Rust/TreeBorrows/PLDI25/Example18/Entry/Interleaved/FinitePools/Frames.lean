module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Keeps StablePermit)
open PhaseScheduler.Peer.Reciprocal (preserve)
open OpenCall (overwrite)
open Concurrent (PoolStep Reducible)

private theorem singleton_script {r : OpenCall.ScalarRel} {p : Sparse.Place} {t s : Source.Expr}
    (script : PhaseScheduler.Peer.Script r p t s) : Script r [p] t s := by
  induction script with
  | done => exact .done
  | write values _ ih => exact .write (by simp) values ih

theorem singleton_peer {r : OpenCall.ScalarRel} {p : Sparse.Place} {t s : Thread}
    (script : PhaseScheduler.Peer.Related r p t s) : PeerRelated r [p] t s := by
  cases script with
  | done => exact .done
  | write values tail => exact .write (by simp) values (singleton_script tail)
  | bind tail => exact .bind (singleton_script tail)

theorem lift_step {program : OpenCall.Program} {s s' : Sparse.State}
    {e : Source.Expr} {next : Thread} (step : Activation.Step program s e next s') :
    Scheduled.Step program s e next s' :=
  (Scheduled.activation_step_iff ⟨_, _, step⟩).mpr step

theorem lookup_peer {peerRel : Footprint → Thread → Thread → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {j : Nat} {thread : Thread} (frames : FramesFor peerRel footprints t s)
    (lookup : t.threads[j + 1]? = some thread) :
    ∃ footprint, footprints[j]? = some footprint := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [frames.targetLength] at bound
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩

theorem replace_selected {pool : Example18.Pool} {i : Nat} {old next : Thread} {state : Sparse.State}
    (found : pool.threads[i]? = some old) :
    (pool.replace i next state).threads[i]? = some next :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).choose

theorem replace_other {pool : Example18.Pool} {i j : Nat} {next : Thread} {state : Sparse.State}
    (apart : j ≠ i) : (pool.replace i next state).threads[j]? = pool.threads[j]? :=
  List.getElem?_set_ne apart.symm

theorem update_frames {peerRel : Footprint → Thread → Thread → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (frames : FramesFor peerRel footprints t s)
    (keep : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint → j + 1 ≠ i →
      ∀ {p : Sparse.Place}, p ∈ footprint → Keeps p t.state stateT ∧ Keeps p s.state stateS)
    (selected : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint → j + 1 = i →
      peerRel footprint nextT nextS ∧ Permits footprint stateT ∧ Permits footprint stateS) :
    FramesFor peerRel footprints (t.replace i nextT stateT) (s.replace i nextS stateS) ∧
      KeepsOthers footprints i t s (t.replace i nextT stateT) (s.replace i nextS stateS) := by
  refine ⟨⟨by simpa [Concurrent.Pool.replace] using frames.targetLength,
    by simpa [Concurrent.Pool.replace] using frames.sourceLength, ?_⟩,
    fun _ different => ⟨replace_other different, replace_other different⟩, keep⟩
  intro j footprint found
  obtain ⟨pt, ps, lookupT, lookupS, script, permitT, permitS⟩ := frames.atPeer found
  by_cases same : j + 1 = i
  · subst i
    exact ⟨nextT, nextS, replace_selected lookupT, replace_selected lookupS, selected found rfl⟩
  · exact ⟨pt, ps, (replace_other same).trans lookupT, (replace_other same).trans lookupS,
      script, fun p hp => preserve (keep found same hp).1 (permitT p hp),
      fun p hp => preserve (keep found same hp).2 (permitS p hp)⟩

theorem overwrite_permit {p : Sparse.Place} {s : Sparse.State}
    (permit : StablePermit p s) (loc : Location) (value : Sparse.Scalar) :
    StablePermit p (overwrite s loc value) := by
  obtain ⟨old, read⟩ := permit.allocated
  refine { permit with allocated := ?_ }
  by_cases same : p.location = loc
  · exact ⟨value, by simp [overwrite, same]⟩
  · exact ⟨old, by simp [overwrite, same, read]⟩

theorem effect_own {r : OpenCall.ScalarRel} {footprint : Footprint} {t s t' s' : Sparse.State}
    (effect : PeerEffect r footprint t s t' s') (permitT : Permits footprint t) (permitS : Permits footprint s) :
    Permits footprint t' ∧ Permits footprint s' := by
  cases effect with
  | idle => exact ⟨permitT, permitS⟩
  | store =>
    exact ⟨fun p hp => overwrite_permit (permitT p hp) _ _, fun p hp => overwrite_permit (permitS p hp) _ _⟩

theorem effect_other {r : OpenCall.ScalarRel} {footprint : Footprint} {q : Sparse.Place}
    {t s t' s' : Sparse.State} (effect : PeerEffect r footprint t s t' s')
    (apart : ∀ p ∈ footprint, q.location.1 ≠ p.location.1) :
    Keeps q t t' ∧ Keeps q s s' := by
  cases effect with
  | idle => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | @store _ _ p member _ =>
    have ne : q.location ≠ p.location := fun same => apart p member (congrArg Prod.fst same)
    exact ⟨⟨by simp [overwrite, ne], rfl⟩, ⟨by simp [overwrite, ne], rfl⟩⟩

/-- A paired peer effect updates its own permits and preserves every
other slot's byte and tree under the current block policy. -/
theorem frame_peer_effect {m : Model} {peerRel : Footprint → Thread → Thread → Prop}
    {fs : List Footprint} {t s : Example18.Pool} {j : Nat} {footprint : Footprint}
    {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (frames : FramesFor peerRel fs t s) (policy : Policy m fs) (atPlace : fs[j]? = some footprint)
    (next : peerRel footprint nextT nextS) (effect : PeerEffect m.scalarRel footprint t.state s.state stateT stateS) :
    FramesFor peerRel fs (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) ∧
      KeepsOthers fs (j + 1) t s (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) := by
  obtain ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer atPlace
  refine update_frames frames ?_ ?_
  · intro k other atOther apart p hp
    exact effect_other effect (fun _ hq =>
      policy.disjoint atOther atPlace (fun eq => apart (congrArg Nat.succ eq)) hp hq)
  · intro k other atOther same
    have eq := Nat.succ.inj same
    subst k
    cases Option.some.inj (atOther.symm.trans atPlace)
    exact ⟨next, effect_own effect pt ps⟩

private theorem activation_progress {program : OpenCall.Program} {r : OpenCall.ScalarRel}
    {footprint : Footprint} {s : Sparse.State} {e : Source.Expr} {peer : Thread}
    (permit : Permits footprint s) (script : PeerRelated r footprint (.inl e) peer) :
    Reducible (Activation.Step program) s e := by
  cases script with
  | write member _ _ => exact ⟨_, _, PhaseScheduler.Peer.store_step _ _ (permit _ member).toPermit⟩
  | bind => exact ⟨_, _, PhaseScheduler.Steps.let_step _ _⟩

theorem peer_progress {program : OpenCall.Program} {r : OpenCall.ScalarRel} {footprint : Footprint}
    {s : Sparse.State} {e : Source.Expr} {peer : Thread} (permit : Permits footprint s)
    (script : PeerRelated r footprint (.inl e) peer) :
    Reducible (Scheduled.Step program) s e := by
  obtain ⟨_, _, step⟩ := activation_progress (program := program) permit script
  exact ⟨_, _, lift_step step⟩

theorem peer_step {m : Model} {footprint : Footprint} {t s t' : Sparse.State}
    {e : Source.Expr} {source next : Thread} (script : PeerRelated m.scalarRel footprint (.inl e) source)
    (permitT : Permits footprint t) (permitS : Permits footprint s)
    (step : Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      PeerRelated m.scalarRel footprint next nextS ∧ PeerEffect m.scalarRel footprint t s t' s' := by
  have ready := activation_progress (program := m.targetProgram) permitT script
  have actual := (Scheduled.activation_step_iff ready).mp step
  cases script with
  | @write p v w _ restS member values rest =>
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Peer.store_inv (permitT p member).toPermit actual
    exact ⟨_, _, .cons (lift_step (PhaseScheduler.Peer.store_step w restS (permitS p member).toPermit)) .refl,
      .bind rest, .store member values⟩
  | @bind _ restS rest =>
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.let_step_inv actual
    refine ⟨_, _, .cons (lift_step (PhaseScheduler.Steps.let_step s restS)) .refl, ?_, .idle⟩
    cases rest with
    | done => exact .done
    | write member values tail => exact .write member values tail

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
