module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Handoff

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Tables Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed FrameTransport)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Programs Reborrow IncomingSite EntryBodies ChildBodies Phase)
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps StablePermit)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (viewFor_length viewFor_state)

private theorem site_policy {m : Model} {site : Option Site} {p : Sparse.Place}
    (policy : PhaseScheduler.Peer.Policy m p) : PhaseScheduler.Peer.Policy (runtime m site) p :=
  ⟨⟨policy.pointerBlock, policy.protectedBlock, policy.publicByte⟩, policy.callees⟩

theorem positioned_transport_in {m : Model} {site : Option Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs (runtime m site) borrow reads) :
    FrameTransport m (PositionedFrames (runtime m site) borrow reads) where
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

private theorem view_position_in {phase : Slot → Slot → Prop} (site : Option Site)
    (plans : Plans) (t s : Pool) :
    AtCaller phase (viewFor site plans t) (viewFor site plans s) ↔ AtCaller phase t s := by
  cases site with
  | some loop => exact view_position loop plans t s
  | none =>
    change AtCaller phase (Family.mask (maskPlans plans) t) (Family.mask (maskPlans plans) s) ↔ _
    unfold AtCaller
    rw [Family.mask_visible _ rfl, Family.mask_visible _ rfl]
    rfl

private theorem view_other_in (site : Option Site) (plans : Plans) {t t' : Pool}
    (len : t'.threads.length = t.threads.length) (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]?)
    {i : Nat} (apart : i ≠ 0) :
    (viewFor site plans t').threads[i]? = (viewFor site plans t).threads[i]? := by
  cases site with
  | some loop => exact view_other loop plans len other apart
  | none =>
    change (Family.mask (maskPlans plans) t').threads[i]? = (Family.mask (maskPlans plans) t).threads[i]?
    rw [Family.mask_lookup, Family.mask_lookup, other i apart]

private theorem positioned_frames_after {m : Model} {site : Option Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s t' s' : Pool}
    (before : PositionedFrames (runtime m site) borrow reads fs (viewFor site plans t) (viewFor site plans s))
    (after : AtCaller (Position (runtime m site) borrow reads) t' s')
    (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?)
    (keeps : ∀ {j : Nat} {fp : Footprint}, fs[j]? = some fp → ∀ {p : Sparse.Place}, p ∈ fp →
      Keeps p t.state t'.state ∧ Keeps p s.state s'.state) :
    t'.threads.length = t.threads.length ∧
    PositionedFrames (runtime m site) borrow reads fs (viewFor site plans t') (viewFor site plans s') := by
  obtain ⟨a, b, atT, atS, _⟩ := (view_position_in site plans t s).mp before.caller
  obtain ⟨a', b', atT', atS', afterPhase⟩ := after
  have lenT := slot_zero_length atT atT' (fun i neq => (other i neq).1)
  have lenS := slot_zero_length atS atS' (fun i neq => (other i neq).2)
  refine ⟨lenT, ⟨?_, (view_position_in site plans t' s').mpr ⟨a', b', atT', atS', afterPhase⟩, before.sites⟩⟩
  constructor
  · rw [viewFor_length, lenT, ← viewFor_length site plans t]
    exact before.peers.targetLength
  · rw [viewFor_length, lenS, ← viewFor_length site plans s]
    exact before.peers.sourceLength
  · intro j footprint found
    obtain ⟨x, y, peerT, peerS, related, pt, ps⟩ := before.peers.atPeer found
    have sameT := view_other_in site plans lenT (fun i neq => (other i neq).1) (Nat.succ_ne_zero j)
    have sameS := view_other_in site plans lenS (fun i neq => (other i neq).2) (Nat.succ_ne_zero j)
    exact ⟨x, y, sameT.trans peerT, sameS.trans peerS, related,
      fun p member => PhaseScheduler.Peer.Reciprocal.preserve_permit
        (by rw [viewFor_state, viewFor_state]; exact (keeps found member).1) (pt p member),
      fun p member => PhaseScheduler.Peer.Reciprocal.preserve_permit
        (by rw [viewFor_state, viewFor_state]; exact (keeps found member).2) (ps p member)⟩

theorem growing_operations_in {m : Model} {site : Option Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs (runtime m site) borrow reads)
    (tables : site.elim True (fun loop => Tables (installed m loop) loop)) :
    OperationsFor m site (PositionedFrames (runtime m site) borrow reads) where
  transport := positioned_transport_in programs
  loopTables := tables
  callerProgress := by
    intro fs plans t s e framed safe found
    exact positioned_progress programs
      ((view_position_in site plans t s).mp framed.caller) safe found
  callerStep := by
    intro fs plans t s t' spawned policy before cycle safe actual
    obtain ⟨empty, n, s', run, caller, rank, other, frame⟩ := positioned_step
      programs ((view_position_in site plans t s).mp before.caller) safe actual
    have keeps {j : Nat} {footprint : Footprint} (found : fs[j]? = some footprint)
        {p : Sparse.Place} (member : p ∈ footprint) : Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
      obtain ⟨_, _, _, _, _, pt, ps⟩ := before.peers.atPeer found
      have targetPermit : StablePermit p t.state := by simpa only [viewFor_state] using pt p member
      have sourcePermit : StablePermit p s.state := by simpa only [viewFor_state] using ps p member
      exact frame p (before.sites found member) (site_policy (policy.permit found member)) targetPermit sourcePermit
    obtain ⟨length, after⟩ := positioned_frames_after before caller other keeps
    have next : LoopCycle site t' s' := by
      cases site with
      | none => trivial
      | some loop =>
        have lookup := other (loop.peer + 1) (Nat.succ_ne_zero _)
        change Cycling loop _ _
        rw [lookup.1, lookup.2]
        exact cycle
    exact ⟨empty, length, n, s', run, after, next, rank, keeps⟩
  returned := by
    intro fs t s i v framed found
    cases i with
    | zero =>
      obtain ⟨atSource, observed⟩ := positioned_returns programs framed.caller found
      exact ⟨_, atSource, observed⟩
    | succ j =>
      have bound := (List.getElem?_eq_some_iff.mp found).1
      rw [framed.peers.targetLength] at bound
      obtain ⟨fp, atPeer⟩ : ∃ fp, fs[j]? = some fp :=
        ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      obtain ⟨_, _, atT, atS, peer, _, _⟩ := framed.peers.atPeer atPeer
      cases Option.some.inj (atT.symm.trans found)
      obtain ⟨rfl, rfl⟩ := (finite_machine (m := runtime m site)).returned peer
      exact ⟨_, atS, rfl, rfl, fun impossible => (Nat.succ_ne_zero j impossible).elim⟩

theorem growing_operations {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue) :
    Operations m site (PositionedFrames (installed m site) borrow reads) :=
  growing_operations_in (installed_programs programs site)
    ⟨by simp [installed, Readers.Loop.install], by simp [installed, Readers.Loop.install], values⟩

theorem growing_adequacy {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue)
    (policy : Policy m fs) (rel : GrowingRelated m site borrow reads fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) :
    GrowingAdequacy m site borrow reads plans t s :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.adequacy_using (growing_operations programs values) policy rel safe

private theorem view_entry_pool (site : Option Site) (plans : Plans) (caller : Slot) (peers : List Thread) :
    viewFor site plans (pool caller peers) = pool caller (viewFor site plans (pool caller peers)).threads.tail := by
  have main : (viewFor site plans (pool caller peers)).threads[0]? = some caller.1 := by
    rw [viewFor, Family.mask_visible _ rfl]
    cases site with
    | none => rfl
    | some loop => exact (List.getElem?_set_ne (Nat.succ_ne_zero loop.peer)).trans rfl
  suffices same : (viewFor site plans (pool caller peers)).threads =
      caller.1 :: (viewFor site plans (pool caller peers)).threads.tail by
    generalize eq : viewFor site plans (pool caller peers) = masked at same ⊢
    have state : masked.state = caller.2 := eq ▸ viewFor_state site plans (pool caller peers)
    cases masked with
    | mk threads memory =>
      change memory = caller.2 at state
      subst memory
      exact congrArg (fun ts => (⟨ts, caller.2⟩ : Pool)) same
  cases found : (viewFor site plans (pool caller peers)).threads with
  | nil => simp [found] at main
  | cons thread tail =>
    have head : thread = caller.1 := Option.some.inj (by simpa only [found, List.getElem?_cons_zero] using main)
    rw [head]
    rfl

theorem growing_literal_related_in {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Option Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : InitialPeersFor rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ Programs m borrow reads ∧ RelatedFor m (PositionedFrames (runtime m site) borrow reads) site fs plans target source := by
  let target := pool (initial t loc old argFT argGT true) peersT
  let source := pool (initial s loc old argFS argGS false) peersS
  let loopT := installFor site programT true
  let loopS := installFor site programS false
  have installedF : EntryBodies loopT loopS argFT argFS := by
    cases site with
    | none => exact bodyF
    | some loop => simpa [loopT, loopS, installFor, Readers.Loop.install, Readers.Loop.Scoped.Protected.EntryBodies] using bodyF
  have installedH : ChildBodies loopT loopS borrow := by
    cases site with
    | none => exact bodyH
    | some loop => simpa [loopT, loopS, installFor, Readers.Loop.install, Readers.Loop.Scoped.Protected.ChildBodies] using bodyH
  have installedG : GCertificate loopT loopS argGT argGS reads allowed rel := by
    cases site with
    | none => exact bodyG
    | some loop =>
      rcases bodyG with flat | ⟨fnT, fnS, atT, atS, applyT, applyS⟩
      · exact .inl ⟨flat.installed, flat.related⟩
      · exact .inr ⟨fnT, fnS, atT, atS, applyT, applyS⟩
  -- The fixed-pool initializer receives only finite certificates at this view.
  -- Its loop parameters are unused in those constructors.
  have frames : FramesFor (Readers.Loop.Peers rel ⟨loc, old, 1⟩ .poison .poison) fs
      (viewFor site plans target) (viewFor site plans source) := by
    refine ⟨peers.frames.targetLength, peers.frames.sourceLength, ?_⟩
    intro j footprint found
    obtain ⟨a, b, atT, atS, code, pt, ps⟩ := peers.frames.atPeer found
    exact ⟨a, b, atT, atS, .finite code, pt, ps⟩
  have viewT := view_entry_pool site plans (initial t loc old argFT argGT true) peersT
  have viewS := view_entry_pool site plans (initial s loc old argFS argGS false) peersS
  rw [viewT, viewS] at frames
  obtain ⟨block, physicalPolicy, programs, caller⟩ :=
    Readers.Loop.Scoped.Protected.literal_related related wfT wfS rootT rootS publicByte bounds
      childSite installedF installedH installedG sites readApart stores otherBlocks zero frames
      (fun {_ _} found {_} mem => ⟨(publicPeers found mem).1, (publicPeers found mem).2.1⟩)
      (fun {_ _} found {_} mem => (publicPeers found mem).2.2.2) pairwise
  let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
  have policy : Policy m fs :=
    ⟨fun {_ _} found {_} mem => by
      have kept := physicalPolicy.permit found mem
      exact ⟨⟨kept.pointerBlock, kept.protectedBlock, kept.publicByte⟩, kept.callees⟩,
      physicalPolicy.disjoint⟩
  have basePrograms : Programs m borrow reads :=
    ⟨bodyF, bodyH, bodyG, readApart, fun p permitted => by
      obtain ⟨pointerBlock, protectedBlock, byte⟩ := programs.storeSite p permitted
      exact ⟨pointerBlock, protectedBlock, byte⟩, zero⟩
  rw [← viewT, ← viewS] at caller
  obtain ⟨a, b, atT, atS, _, position⟩ := caller
  have paired : Position (runtime m site) borrow reads
      (a, (viewFor site plans target).state) (b, (viewFor site plans source).state) := by
    rcases position with ⟨_, pre⟩ | ⟨phase, _⟩
    · exact .entry pre
    · exact .phase phase
  refine ⟨block, policy, basePrograms, peers.length, ⟨peers.frames, ⟨a, b, atT, atS, paired⟩, ?_⟩,
    peers.loopPlace, peers.loopOrdinary, peers.loop, ?_⟩
  · exact fun found mem => (publicPeers found mem).2.2.1
  · intro j plan found
    have cert := peers.atPending found
    refine ⟨cert, ?_⟩
    intro p mem value byte
    change t.heap p.location = some value at byte
    have initialByte := related.heap p.location (by rw [byte]; rfl)
    exact (initialByte.resolve_right (publicPeers cert.footprint mem).2.1) value byte

theorem growing_literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : InitialPeers rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ Programs m borrow reads ∧ GrowingRelated m site borrow reads fs plans target source :=
  growing_literal_related_in related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers publicPeers pairwise

theorem growing_literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : InitialPeers rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (values : rel site.targetValue site.sourceValue)
    (safe : Finite.Safe (Readers.Loop.install programS site.place site.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      GrowingAdequacy m site borrow reads plans target source := by
  obtain ⟨block, policy, programs, initialRel⟩ :=
    growing_literal_related related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
      sites readApart stores otherBlocks zero peers publicPeers pairwise
  exact ⟨block, growing_adequacy programs values policy initialRel safe⟩
end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
