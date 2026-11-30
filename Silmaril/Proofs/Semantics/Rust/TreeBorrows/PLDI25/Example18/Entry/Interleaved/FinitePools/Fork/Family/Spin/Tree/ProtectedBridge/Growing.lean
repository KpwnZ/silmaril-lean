module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Handoff

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Tables Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed FrameTransport)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Programs Reborrow PeerSites Phase)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Keeps StablePermit)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

private theorem site_policy {m : Model} {site : Site} {p : Sparse.Place}
    (policy : PhaseScheduler.Peer.Policy m p) : PhaseScheduler.Peer.Policy (installed m site) p :=
  ⟨⟨policy.pointerBlock, policy.protectedBlock, policy.publicByte⟩, policy.callees⟩

theorem positioned_transport {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs (installed m site) borrow reads) :
    FrameTransport m (PositionedFrames (installed m site) borrow reads) where
  frames := PositionedFrames.peers
  effect := by
    intro fs t s j f nextT nextS stateT stateS policy before found next effect
    obtain ⟨frames, keeps⟩ := frame_peer_effect before.peers policy found next effect
    obtain ⟨_, _, _, _, _, pt, ps⟩ := before.peers.atPeer found
    obtain ⟨a, b, atT, atS, caller⟩ := before.caller
    have lookup := keeps.1 0 (Nat.zero_ne_add_one j)
    have paired := positioned_effect programs
      (fun p member => ⟨site_policy (policy.permit found member), before.sites found member⟩)
      pt ps caller effect
    exact ⟨⟨frames, ⟨a, b, lookup.1.trans atT, lookup.2.trans atS, paired⟩, before.sites⟩, keeps⟩
  append := by
    intro fs t s j parent child pt ps ct cs before split parentPair childPair
    obtain ⟨a, b, atT, atS, caller⟩ := before.caller
    have lookup (p : Pool) (thread next : Thread) (spawn : Source.Expr)
        (found : p.threads[0]? = some thread) :
        (replaceAndAppend p (j + 1) next p.state [spawn]).threads[0]? = some thread := by
      have bound := (List.getElem?_eq_some_iff.mp found).1
      rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using bound),
        List.getElem?_set_ne (Nat.succ_ne_zero j)]
      exact found
    exact ⟨frames_append (m := m) before.peers split parentPair childPair,
      ⟨a, b, lookup t a pt ct atT, lookup s b ps cs atS, caller⟩,
      fun {_ _ p} atSite member => split_sites (admit := fun q => q.location.1 ≠ borrow.location.1)
        (fun {_ _} atOld {_} inside => before.sites atOld inside) split atSite member⟩

private theorem slot_zero_length {t t' : Pool} {a a' : Thread}
    (found : t.threads[0]? = some a) (found' : t'.threads[0]? = some a')
    (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]?) :
    t'.threads.length = t.threads.length := by
  cases ht : t.threads with
  | nil => simp [ht] at found
  | cons hd tl =>
    cases ht' : t'.threads with
    | nil => simp [ht'] at found'
    | cons hd' tl' =>
      have eq : tl' = tl := by
        apply List.ext_getElem?
        intro i
        simpa only [ht, ht', List.getElem?_cons_succ] using other (i + 1) (Nat.succ_ne_zero _)
      simp only [eq, List.length_cons]

private theorem view_length (site : Site) (plans : Plans) (t : Pool) :
    (view site plans t).threads.length = t.threads.length := by
  simp only [view, Family.mask_length, Family.Spin.park, Concurrent.Pool.replace, List.length_set]

private theorem view_other (site : Site) (plans : Plans) {t t' : Pool}
    (len : t'.threads.length = t.threads.length) (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]?)
    {i : Nat} (apart : i ≠ 0) :
    (view site plans t').threads[i]? = (view site plans t).threads[i]? := by
  rw [view, view, Family.mask_lookup, Family.mask_lookup]
  congr 1
  change (t'.threads.set (site.peer + 1) _)[i]? = (t.threads.set (site.peer + 1) _)[i]?
  by_cases selected : i = site.peer + 1
  · subst i
    by_cases old : site.peer + 1 < t.threads.length
    · rw [List.getElem?_set_self old, List.getElem?_set_self (len.symm ▸ old)]
    · have outside := Nat.le_of_not_gt old
      have current : t'.threads.length ≤ site.peer + 1 := len.symm ▸ outside
      rw [List.getElem?_eq_none (by simpa using current),
        List.getElem?_eq_none (by simpa using outside)]
  · rw [List.getElem?_set_ne (Ne.symm selected), List.getElem?_set_ne (Ne.symm selected), other _ apart]

private theorem positioned_frames_after {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s t' s' : Pool}
    (before : PositionedFrames (installed m site) borrow reads fs (view site plans t) (view site plans s))
    (after : AtCaller (Position (installed m site) borrow reads) t' s')
    (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?)
    (keeps : ∀ {j : Nat} {fp : Footprint}, fs[j]? = some fp → ∀ {p : Sparse.Place}, p ∈ fp →
      Keeps p t.state t'.state ∧ Keeps p s.state s'.state) :
    t'.threads.length = t.threads.length ∧
    PositionedFrames (installed m site) borrow reads fs (view site plans t') (view site plans s') := by
  obtain ⟨a, b, atT, atS, _⟩ := (view_position site plans t s).mp before.caller
  obtain ⟨a', b', atT', atS', afterPhase⟩ := after
  have lenT := slot_zero_length atT atT' (fun i neq => (other i neq).1)
  have lenS := slot_zero_length atS atS' (fun i neq => (other i neq).2)
  refine ⟨lenT, ⟨?_, (view_position site plans t' s').mpr ⟨a', b', atT', atS', afterPhase⟩, before.sites⟩⟩
  constructor
  · rw [view_length, lenT, ← view_length site plans t]
    exact before.peers.targetLength
  · rw [view_length, lenS, ← view_length site plans s]
    exact before.peers.sourceLength
  · intro j footprint found
    obtain ⟨x, y, peerT, peerS, related, pt, ps⟩ := before.peers.atPeer found
    have sameT := view_other site plans lenT (fun i neq => (other i neq).1) (Nat.succ_ne_zero j)
    have sameS := view_other site plans lenS (fun i neq => (other i neq).2) (Nat.succ_ne_zero j)
    exact ⟨x, y, sameT.trans peerT, sameS.trans peerS, related,
      fun p member => PhaseScheduler.Peer.Reciprocal.preserve_permit (keeps found member).1 (pt p member),
      fun p member => PhaseScheduler.Peer.Reciprocal.preserve_permit (keeps found member).2 (ps p member)⟩

theorem growing_operations {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue) :
    Operations m site (PositionedFrames (installed m site) borrow reads) where
  transport := positioned_transport (installed_programs programs site)
  loopTables := ⟨by simp [installed, Readers.Loop.install], by simp [installed, Readers.Loop.install], values⟩
  callerProgress := by
    intro fs plans t s e framed safe found
    exact positioned_progress (installed_programs programs site)
      ((view_position site plans t s).mp framed.caller) safe found
  callerStep := by
    intro fs plans t s t' spawned policy before cycle safe actual
    obtain ⟨empty, n, s', run, caller, rank, other, frame⟩ := positioned_step
      (installed_programs programs site) ((view_position site plans t s).mp before.caller) safe actual
    have keeps {j : Nat} {footprint : Footprint} (found : fs[j]? = some footprint)
        {p : Sparse.Place} (member : p ∈ footprint) : Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
      obtain ⟨_, _, _, _, _, pt, ps⟩ := before.peers.atPeer found
      exact frame p (before.sites found member) (site_policy (policy.permit found member)) (pt p member) (ps p member)
    obtain ⟨length, after⟩ := positioned_frames_after before caller other keeps
    have lookup := other (site.peer + 1) (Nat.succ_ne_zero _)
    exact ⟨empty, length, n, s', run, after, by simpa only [lookup.1, lookup.2], rank, keeps⟩
  returned := by
    intro fs t s i v framed found
    cases i with
    | zero =>
      obtain ⟨atSource, observed⟩ := positioned_returns (installed_programs programs site) framed.caller found
      exact ⟨_, atSource, observed⟩
    | succ j =>
      have bound := (List.getElem?_eq_some_iff.mp found).1
      rw [framed.peers.targetLength] at bound
      obtain ⟨fp, atPeer⟩ : ∃ fp, fs[j]? = some fp :=
        ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      obtain ⟨_, _, atT, atS, peer, _, _⟩ := framed.peers.atPeer atPeer
      cases Option.some.inj (atT.symm.trans found)
      obtain ⟨rfl, rfl⟩ := (finite_machine (m := installed m site)).returned peer
      exact ⟨_, atS, rfl, rfl, fun impossible => (Nat.succ_ne_zero j impossible).elim⟩

theorem growing_initial {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool} {a b : Thread} {n : Nat}
    (peers : InitialPeers m.scalarRel site fs plans t s) (sites : PeerSites borrow fs)
    (atT : t.threads[0]? = some a) (atS : s.threads[0]? = some b)
    (pre : PrefixPairFor (installed m site) (Phase (installed m site) borrow reads) n
      (a, t.state) (b, s.state))
    (publicBytes : ∀ {j : Nat} {fp : Footprint}, fs[j]? = some fp → ∀ p ∈ fp,
      PublicAt m.scalarRel t.state.heap s.state.heap p.location) :
    GrowingRelated m site borrow reads fs plans t s := by
  have caller := (view_position site plans t s).mpr
    ⟨a, b, atT, atS, position_of_prefix pre⟩
  exact ⟨peers.length, ⟨peers.frames, caller, sites⟩, peers.loopPlace, peers.loopOrdinary, peers.loop,
    fun found => ⟨peers.atPending found, publicBytes (peers.atPending found).footprint⟩⟩

theorem growing_adequacy {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue)
    (policy : Policy m fs) (rel : GrowingRelated m site borrow reads fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) :
    GrowingAdequacy m site borrow reads plans t s :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.adequacy_using (growing_operations programs values) policy rel safe

theorem growing_literal_adequacy {m : Model} {site : Site} {borrow : Reborrow}
    {reads : Sparse.Place → Prop} {fs : List Footprint} {plans : Plans} {t s : Sparse.State}
    {old : Sparse.NumericTag} {peersT peersS : List Thread}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue)
    (policy : Policy m fs) (sites : PeerSites borrow fs)
    (pre : PrefixPairFor (installed m site) (Phase (installed m site) borrow reads) 12
      (Example18.Entry.Scheduled.initial t m.loc old m.argFT m.argGT true)
      (Example18.Entry.Scheduled.initial s m.loc old m.argFS m.argGS false))
    (peers : InitialPeers m.scalarRel site fs plans
      (pool (Example18.Entry.Scheduled.initial t m.loc old m.argFT m.argGT true) peersT)
      (pool (Example18.Entry.Scheduled.initial s m.loc old m.argFS m.argGS false) peersS))
    (publicBytes : ∀ {j : Nat} {fp : Footprint}, fs[j]? = some fp → ∀ p ∈ fp,
      PublicAt m.scalarRel t.heap s.heap p.location)
    (safe : Finite.Safe (installed m site).sourceProgram
      (pool (Example18.Entry.Scheduled.initial s m.loc old m.argFS m.argGS false) peersS)) :
    GrowingAdequacy m site borrow reads plans
      (pool (Example18.Entry.Scheduled.initial t m.loc old m.argFT m.argGT true) peersT)
      (pool (Example18.Entry.Scheduled.initial s m.loc old m.argFS m.argGS false) peersS) :=
  growing_adequacy programs values policy (growing_initial peers sites rfl rfl pre publicBytes) safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
