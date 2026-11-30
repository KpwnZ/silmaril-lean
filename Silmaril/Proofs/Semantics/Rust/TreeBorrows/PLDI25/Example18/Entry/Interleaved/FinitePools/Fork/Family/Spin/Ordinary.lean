module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans pendingAt mask)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
open PhaseScheduler (Model)
open Concurrent (Reducible)
open Example18.Entry

private theorem cycle_progress {m : Model} {site : Site} {s : Sparse.State}
    {e : Source.Expr} {source : Thread} (tables : Tables m site)
    (permit : PhaseScheduler.Peer.StablePermit site.place s)
    (phase : Cycling site (some (.inl e)) (some source)) :
    Reducible (Scheduled.Step m.targetProgram) s e := by
  cases phase with
  | call => exact ⟨_, _, Readers.Loop.dispatch tables.target s⟩
  | write => exact ⟨_, _, Readers.Loop.store permit.toPermit⟩
  | discard => exact ⟨_, _, Readers.Loop.bind s⟩

private theorem cycle_step {m : Model} {site : Site} {t s t' : Sparse.State}
    {e : Source.Expr} {source next : Thread} (tables : Tables m site)
    (pt : PhaseScheduler.Peer.StablePermit site.place t) (ps : PhaseScheduler.Peer.StablePermit site.place s)
    (phase : Cycling site (some (.inl e)) (some source))
    (actual : Scheduled.Step m.targetProgram t e next t') :
    ∃ eS nextS s', source = .inl eS ∧ Scheduled.Step m.sourceProgram s eS nextS s' ∧
      Cycling site (some next) (some nextS) ∧ PeerEffect m.scalarRel [site.place] t s t' s' := by
  cases phase with
  | call =>
    obtain ⟨rfl, rfl⟩ := Readers.Loop.dispatch_inv tables.target actual
    exact ⟨_, _, _, rfl, Readers.Loop.dispatch tables.source s, .write, .idle⟩
  | write =>
    obtain ⟨rfl, rfl⟩ := Readers.Loop.store_inv pt.toPermit actual
    exact ⟨_, _, _, rfl, Readers.Loop.store ps.toPermit, .discard, .store (by simp) tables.values⟩
  | discard =>
    obtain ⟨rfl, rfl⟩ := Readers.Loop.bind_inv actual
    exact ⟨_, _, _, rfl, Readers.Loop.bind s, .call, .idle⟩

private theorem cycle_at {site : Site} {t s : Pool}
    (cycle : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?) :
    ∃ e f, t.threads[site.peer + 1]? = some (.inl e) ∧
      s.threads[site.peer + 1]? = some (.inl f) ∧ Cycling site (some (.inl e)) (some (.inl f)) := by
  generalize t.threads[site.peer + 1]? = a at cycle
  generalize s.threads[site.peer + 1]? = b at cycle
  cases cycle
  · exact ⟨_, _, rfl, rfl, .call⟩
  · exact ⟨_, _, rfl, rfl, .write⟩
  · exact ⟨_, _, rfl, rfl, .discard⟩

private theorem selected_bound {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (rel : Related m site fs plans t s)
    (found : t.threads[i]? = some (.inl e)) :
    ∃ j f, i = j + 1 ∧ fs[j]? = some f := by
  cases i with
  | zero =>
    rw [rel.mainT] at found
    cases found
  | succ j =>
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [(pool_lengths rel).1] at bound
    exact ⟨j, _, rfl, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩

private theorem shadow_replace (site : Site) {plans : Plans} (p : Pool) {i : Nat}
    (visible : pendingAt plans i = none) (next : Thread) (state : Sparse.State) :
    mask plans (park site (p.replace i next state)) =
      (mask plans (park site p)).replace i (if i = site.peer + 1 then .inr (.val []) else next) state := by
  rw [park_replace, Family.mask_replace _ visible]

private theorem after_ordinary {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {f : Footprint} {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (policy : Policy m fs) (rel : Related m site fs plans t s)
    (atPlace : fs[j]? = some f) (visible : pendingAt plans (j + 1) = none)
    (next : PeerRelated m.scalarRel f
      (if j + 1 = site.peer + 1 then .inr (.val []) else nextT)
      (if j + 1 = site.peer + 1 then .inr (.val []) else nextS))
    (effect : PeerEffect m.scalarRel f t.state s.state stateT stateS)
    (cycling : Cycling site (t.replace (j + 1) nextT stateT).threads[site.peer + 1]?
      (s.replace (j + 1) nextS stateS).threads[site.peer + 1]?) :
    Related m site fs plans (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) ∧
      KeepsOthers fs (j + 1) t s (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) := by
  obtain ⟨_, _, _, _, frames, _⟩ := rel.family.framed
  obtain ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer atPlace
  obtain ⟨updated, kept⟩ := frame_peer_effect frames policy atPlace next effect
  have mainT : (t.replace (j + 1) nextT stateT).threads[0]? = some (.inr (.val [])) :=
    (List.getElem?_set_ne (Nat.succ_ne_zero j)).trans rel.mainT
  have mainS : (s.replace (j + 1) nextS stateS).threads[0]? = some (.inr (.val [])) :=
    (List.getElem?_set_ne (Nat.succ_ne_zero j)).trans rel.mainS
  have post := post_effect policy atPlace pt ps rel.post effect
  refine ⟨⟨⟨rel.family.length, ?_, ?_⟩, rel.loopPlace, rel.loopOrdinary, cycling, mainT, mainS, post⟩,
    ⟨fun k other => ⟨List.getElem?_set_ne other.symm, List.getElem?_set_ne other.symm⟩, kept.2⟩⟩
  · rw [← shadow_replace _ _ visible] at updated
    rw [← shadow_replace _ _ visible] at updated
    exact frames_returned updated
      ((Family.mask_visible _ rfl).trans ((park_other _ _ (Nat.zero_ne_add_one _)).trans mainT))
      ((Family.mask_visible _ rfl).trans ((park_other _ _ (Nat.zero_ne_add_one _)).trans mainS)) post
  · intro k plan atPlan
    have other : k + 1 ≠ j + 1 := by
      intro eq
      have marked := Family.at_pending_iff.mpr atPlan
      rw [eq, visible] at marked
      cases marked
    have notLoop : k ≠ site.peer := by
      intro eq
      rw [eq, rel.loopOrdinary] at atPlan
      cases atPlan
    have apart : k + 1 ≠ site.peer + 1 := fun eq => notLoop (Nat.succ.inj eq)
    have cert := rel.family.atPending atPlan
    exact {cert with
      target := (park_other _ _ apart).trans (List.getElem?_set_ne other.symm) |>.trans
        ((park_other _ _ apart).symm.trans cert.target)
      source := (park_other _ _ apart).trans (List.getElem?_set_ne other.symm) |>.trans
        ((park_other _ _ apart).symm.trans cert.source)}

theorem ordinary_progress {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (tables : Tables m site) (rel : Related m site fs plans t s)
    (visible : pendingAt plans i = none) (found : t.threads[i]? = some (.inl e)) :
    Reducible (Scheduled.Step m.targetProgram) t.state e := by
  obtain ⟨j, f, rfl, atPlace⟩ := selected_bound rel found
  obtain ⟨_, _, _, _, frames, _⟩ := rel.family.framed
  obtain ⟨_, _, atT, _, paired, pt, _⟩ := frames.atPeer atPlace
  by_cases loop : j = site.peer
  · subst j
    cases Option.some.inj (atPlace.symm.trans rel.loopPlace)
    obtain ⟨eT, eS, liveT, _, cycling⟩ := cycle_at rel.loop
    cases Option.some.inj (found.symm.trans liveT)
    exact cycle_progress tables (pt site.place (by simp)) cycling
  · have eq : j + 1 ≠ site.peer + 1 := fun h => loop (Nat.succ.inj h)
    cases Option.some.inj (atT.symm.trans ((Family.mask_visible _ visible).trans ((park_other _ _ eq).trans found)))
    exact finite_machine.progress pt paired

theorem match_ordinary {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (tables : Tables m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (visible : pendingAt plans i = none) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step m.sourceProgram s i [] s' ∧ Related m site fs plans t' s' ∧ KeepsOthers fs i t s t' s' := by
  obtain ⟨e, found⟩ := Finite.selected_lookup actual
  have empty := Finite.empty_of_ready found (ordinary_progress tables rel visible found) actual
  subst spawned
  obtain ⟨j, f, rfl, atPlace⟩ := selected_bound rel found
  obtain ⟨_, _, _, _, frames, _⟩ := rel.family.framed
  obtain ⟨_, _, atT, atS, paired, pt, ps⟩ := frames.atPeer atPlace
  cases empty_step_iff.mp actual with
  | @run expr next state atActual edge =>
    cases Option.some.inj (found.symm.trans atActual)
    refine ⟨rfl, List.length_set, ?_⟩
    by_cases loop : j = site.peer
    · subst j
      cases Option.some.inj (atPlace.symm.trans rel.loopPlace)
      obtain ⟨eT, eS, liveT, liveS, cycling⟩ := cycle_at rel.loop
      cases Option.some.inj (found.symm.trans liveT)
      obtain ⟨_, nextS, _, sourceEq, source, after, effect⟩ :=
        cycle_step tables (pt site.place (by simp)) (ps site.place (by simp)) cycling edge
      cases Sum.inl.inj sourceEq
      have ⟨rel', kept⟩ := after_ordinary (nextT := next) (nextS := nextS) policy rel atPlace visible (by simp; exact .done) effect
        (by
          change Cycling site (t.threads.set (site.peer + 1) next)[site.peer + 1]?
            (s.threads.set (site.peer + 1) nextS)[site.peer + 1]?
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp liveS).1]
          exact after)
      exact ⟨_, empty_step_iff.mpr (.run liveS source), rel', kept⟩
    · have neq : j + 1 ≠ site.peer + 1 := fun h => loop (Nat.succ.inj h)
      cases Option.some.inj (atT.symm.trans ((Family.mask_visible _ visible).trans ((park_other _ _ neq).trans found)))
      obtain ⟨nextS, _, run, nextPair, effect⟩ := finite_machine.step paired pt ps edge
      cases run with
      | cons source tail =>
        cases tail
        have liveS := (park_other _ _ neq).symm.trans ((Family.mask_visible _ visible).symm.trans atS)
        have ⟨rel', kept⟩ := after_ordinary (nextT := next) (nextS := nextS) policy rel atPlace visible (by simpa [loop] using nextPair) effect
          (by
            simp only [Concurrent.Pool.replace, List.getElem?_set_ne neq]
            exact rel.loop)
        exact ⟨_, empty_step_iff.mpr (.run liveS source), rel', kept⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
