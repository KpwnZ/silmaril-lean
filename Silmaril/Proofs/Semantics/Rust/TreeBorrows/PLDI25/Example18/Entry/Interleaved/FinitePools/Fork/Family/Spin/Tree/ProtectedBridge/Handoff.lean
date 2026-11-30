module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Bridge
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Replay
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (Prefix)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps StablePermit Unprotected)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open OpenCall (overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

theorem position_of_prefix {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {n : Nat} (pre : PrefixPairFor m (Phase m borrow reads) n t s) :
    Position m borrow reads t s := by
  cases n with
  | succ => exact .entry pre
  | zero =>
    cases pre with
    | pair target source phase =>
      cases target
      cases source
      exact .phase phase

private theorem prefix_edge {program : OpenCall.Program} {ref cell : Block}
    {e out : Source.Expr} {s next : Sparse.State}
    (checked : Source.PrimStep (Interleaved.Head program ref cell) e s out next []) :
    Scheduled.Step program s e (asThread out) next := by
  obtain ⟨frames, _, _, input, output, rule, _⟩ := checked
  exact ⟨out, ⟨frames, _, _, input, output, .inl rule⟩, rfl⟩

private theorem prefix_running {program : OpenCall.Program} {ref cell : Block}
    {n : Nat} {s last : Slot} (p : Prefix program ref cell (n + 1) s last) :
    ∃ e, s.1 = .inl e := by
  cases p
  exact ⟨_, rfl⟩

private theorem physical_prefix {program : OpenCall.Program} {ref cell : Block} {n : Nat}
    {a last : Slot} {p : Pool}
    (pre : Prefix program ref cell n a last) (atMain : p.threads[0]? = some a.1) (state : p.state = a.2) :
    ∃ p', Finite.Steps program p (List.replicate n 0) p' ∧
      p'.threads[0]? = some last.1 ∧ p'.state = last.2 ∧
      ∀ i, i ≠ 0 → p'.threads[i]? = p.threads[i]? := by
  induction pre generalizing p with
  | done => exact ⟨p, .refl, atMain, state, fun _ _ => rfl⟩
  | @advance n e out before after last checked _ ih =>
    change p.state = before at state
    have edge : Scheduled.Step program p.state e (asThread out) after := state.symm ▸ prefix_edge checked
    obtain ⟨p', run, atLast, state', unchanged⟩ :=
      ih (p := p.replace 0 _ _) (List.getElem?_set_self (List.getElem?_eq_some_iff.mp atMain).1) rfl
    refine ⟨p', .cons (empty_step_iff.mpr (.run atMain edge)) run, atLast, state', ?_⟩
    intro i apart
    exact (unchanged i apart).trans (List.getElem?_set_ne apart.symm)

theorem finish_entry {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {mt ms : Thread} {n : Nat}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m (Phase m borrow reads) n (mt, t.state) (ms, s.state)) :
    ∃ t' s', Finite.Steps m.targetProgram t (List.replicate n 0) t' ∧
      Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller (Phase m borrow reads) t' s' ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? := by
  cases pre with
  | pair preT preS paired =>
    obtain ⟨t', runT, foundT, stateT, oldT⟩ := physical_prefix preT atT rfl
    obtain ⟨s', runS, foundS, stateS, oldS⟩ := physical_prefix preS atS rfl
    exact ⟨t', s', runT, runS, ⟨_, _, foundT, foundS, by simpa only [stateT, stateS]⟩,
      fun i apart => ⟨oldT i apart, oldS i apart⟩⟩

theorem positioned_progress {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {e : Source.Expr} (programs : Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (safe : Finite.Safe m.sourceProgram s)
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' := by
  obtain ⟨a, b, atT, atS, related⟩ := position
  cases Option.some.inj (atT.symm.trans running)
  cases related with
  | entry pre =>
    cases pre with
    | pair target source phase =>
      cases target with
      | advance checked rest =>
        exact ⟨_, empty_step_iff.mpr (.run atT (prefix_edge checked))⟩
  | phase phase =>
    exact caller_progress (physical_caller programs) ⟨_, _, atT, atS, phase⟩ safe
      (fun _ found => Option.some.inj (atS.symm.trans found) ▸ phase_replay_no_fork programs phase) atT

private theorem entry_match {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {mt ms : Thread} {n : Nat} {spawned : List Source.Expr}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m (Phase m borrow reads) (n + 1) (mt, t.state) (ms, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Position m borrow reads) t' s' ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, PhaseScheduler.Peer.Policy m p → StablePermit p t.state → StablePermit p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  cases pre with
  | pair a b paired =>
    cases a with
    | advance planT restT =>
      cases b with
      | advance planS restS =>
        have scheduledT := prefix_edge planT
        have scheduledS := prefix_edge planS
        have noFork := Finite.empty_of_ready atT ⟨_, _, scheduledT⟩ actual
        subst spawned
        cases empty_step_iff.mp actual with
        | run lookup edge =>
          cases Option.some.inj (atT.symm.trans lookup)
          obtain ⟨_, primitive, rfl⟩ := edge
          obtain ⟨frames, redex, reduct, input, output, rule, _⟩ := planT
          have eq := Scheduled.primitive_unique ⟨frames, redex, reduct, input, output, rule⟩ primitive
          cases eq
          refine ⟨rfl, _, empty_step_iff.mpr (.run atS scheduledS), ⟨_, _,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1,
            position_of_prefix (.pair restT restS paired)⟩, ?_, ?_⟩
          · intro i apart
            exact ⟨List.getElem?_set_ne apart.symm, List.getElem?_set_ne apart.symm⟩
          · intro p policy permitT permitS
            have checked : Source.PrimStep (Interleaved.Head m.targetProgram m.loc.1 m.cell.location.1) _ _ _ _ [] :=
              ⟨frames, redex, reduct, input, output, rule, by assumption⟩
            exact ⟨(Interleaved.advance policy.protectedBlock policy.pointerBlock permitT
              (.advance checked restT) rfl scheduledT).2.1,
              (Interleaved.advance policy.protectedBlock policy.pointerBlock permitS
                (.advance planS restS) rfl scheduledS).2.1⟩

theorem positioned_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {spawned : List Source.Expr} (programs : Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (safe : Finite.Safe m.sourceProgram s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller (Position m borrow reads) t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, p.location.1 ≠ borrow.location.1 → PhaseScheduler.Peer.Policy m p →
        StablePermit p t.state → StablePermit p s.state → Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  obtain ⟨a, b, atT, atS, related⟩ := position
  cases related with
  | entry pre =>
    obtain ⟨empty, s', run, phase, others, frame⟩ := entry_match atT atS pre actual
    exact ⟨empty, 1, s', .cons run .refl, phase, nofun, others, fun p _ => frame p⟩
  | phase phase =>
    have noFork : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state) :=
      fun _ found => Option.some.inj (atS.symm.trans found) ▸ phase_replay_no_fork programs phase
    obtain ⟨empty, n, s', run, after, rank, others, frame⟩ :=
      caller_step (physical_caller programs) ⟨_, _, atT, atS, phase⟩ safe noFork actual
    obtain ⟨a', b', lookupT, lookupS, after⟩ := after
    exact ⟨empty, n, s', run, ⟨a', b', lookupT, lookupS, .phase after⟩, rank, others,
      fun p site policy pt ps => frame p site policy pt.unprotected ps.unprotected⟩

theorem positioned_effect {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {ts ss : Thread} {t s t' s' : Sparse.State} {footprint : Footprint}
    (programs : Programs m borrow reads)
    (policy : ∀ p ∈ footprint, PhaseScheduler.Peer.Policy m p ∧ p.location.1 ≠ borrow.location.1)
    (pt : Permits footprint t) (ps : Permits footprint s)
    (position : Position m borrow reads (ts, t) (ss, s))
    (effect : PeerEffect m.scalarRel footprint t s t' s') :
    Position m borrow reads (ts, t') (ss, s') := by
  cases effect with
  | idle => exact position
  | @store v w p member values =>
    obtain ⟨pPolicy, outside⟩ := policy p member
    obtain ⟨_, byteT⟩ := (pt p member).allocated
    obtain ⟨_, byteS⟩ := (ps p member).allocated
    let caller := physical_caller programs
    cases position with
    | phase phase => exact .phase (caller.overwrite outside pPolicy values byteT byteS phase)
    | entry pre =>
      cases pre with
      | pair preT preS phase =>
        obtain ⟨runT, keepT⟩ := Interleaved.transport (v := v)
          pPolicy.protectedBlock pPolicy.pointerBlock byteT preT
        obtain ⟨runS, keepS⟩ := Interleaved.transport (v := w)
          pPolicy.protectedBlock pPolicy.pointerBlock byteS preS
        exact .entry (.pair runT runS (caller.overwrite outside pPolicy values
          (keepT.heap.trans byteT) (keepS.heap.trans byteS) phase))

theorem positioned_returns {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {v : Source.Result} (programs : Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (returned : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) := by
  obtain ⟨a, b, atT, atS, related⟩ := position
  cases Option.some.inj (atT.symm.trans returned)
  cases related with
  | entry before =>
    cases before with
    | pair preT preS phase =>
      obtain ⟨_, impossible⟩ := prefix_running preT
      cases impossible
  | phase phase =>
    exact caller_returns (physical_caller programs) ⟨_, _, atT, atS, phase⟩ atT

theorem positioned_peer_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {t s t' : Pool} {j : Nat} {footprint : Footprint} {spawned : List Source.Expr}
    (programs : Programs m borrow reads) (policy : Policy m fs) (sites : PeerSites borrow fs)
    (position : AtCaller (Position m borrow reads) t s) (frames : Frames m.scalarRel fs t s)
    (selected : fs[j]? = some footprint) (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
      AtCaller (Position m borrow reads) t' s' ∧ Frames m.scalarRel fs t' s' ∧
      KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨a, b, atT, atS, paired, pt, ps⟩ := frames.atPeer selected
  obtain ⟨e, running⟩ := Finite.selected_lookup actual
  cases Option.some.inj (atT.symm.trans running)
  have machine : PeerMachine m (PeerRelated m.scalarRel) := finite_machine
  have noFork := Finite.empty_of_ready atT (machine.progress pt paired) actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run lookup edge =>
    cases Option.some.inj (atT.symm.trans lookup)
    obtain ⟨nextS, stateS, runS, related, effect⟩ := machine.step paired pt ps edge
    cases runS with
    | cons source rest =>
      cases rest
      obtain ⟨updated, keeps⟩ := frame_peer_effect frames policy selected related effect
      obtain ⟨a, b, mainT, mainS, caller⟩ := position
      have unchanged := keeps.1 0 (Nat.zero_ne_add_one j)
      have nextCaller := positioned_effect programs (fun p mem => ⟨policy.permit selected mem, sites selected mem⟩)
        pt ps caller effect
      exact ⟨rfl, _, empty_step_iff.mpr (.run atS source),
        ⟨a, b, unchanged.1.trans mainT, unchanged.2.trans mainS, nextCaller⟩, updated, keeps⟩

theorem installed_programs {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) (site : Family.Spin.Site) :
    Programs (Family.Spin.Entry.installed m site) borrow reads := by
  refine ⟨?_, ?_, ?_, programs.readSite, ?_, programs.zero⟩
  · simpa [Readers.Loop.Scoped.Protected.EntryBodies, Family.Spin.Entry.installed, Readers.Loop.install]
      using programs.f
  · simpa [Readers.Loop.Scoped.Protected.ChildBodies, Family.Spin.Entry.installed, Readers.Loop.install]
      using programs.h
  · rcases programs.g with flat | ⟨fnT, fnS, target, source, appliedT, appliedS⟩
    · exact .inl ⟨flat.installed, flat.related⟩
    · exact .inr ⟨fnT, fnS, target, source, appliedT, appliedS⟩
  · intro p admitted
    obtain ⟨pointerBlock, protectedBlock, publicByte⟩ := programs.storeSite p admitted
    exact ⟨pointerBlock, protectedBlock, publicByte⟩

theorem view_position {phase : Slot → Slot → Prop} (site : Family.Spin.Site)
    (plans : Family.Spin.Tree.Plans) (t s : Pool) :
    AtCaller phase (Family.Spin.Tree.view site plans t) (Family.Spin.Tree.view site plans s) ↔
      AtCaller phase t s := by
  have atZero (p : Pool) : (Family.Spin.Tree.view site plans p).threads[0]? = p.threads[0]? := by
    rw [Family.Spin.Tree.view, Family.mask_visible _ rfl]
    exact List.getElem?_set_ne (Nat.succ_ne_zero _)
  simp only [AtCaller, atZero]
  rfl

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
