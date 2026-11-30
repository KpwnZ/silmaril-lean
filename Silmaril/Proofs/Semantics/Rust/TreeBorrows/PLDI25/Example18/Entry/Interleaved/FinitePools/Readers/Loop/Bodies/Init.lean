module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables CallerCode)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
open Scheduled (model initial)
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule)
open Concurrent (PoolSafe ScheduledRun)

theorem literal_frames {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {placesF placesG allowed : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (sitesF : ReadSites placesF view owners loc t s) (sitesG : ReadSites placesG view owners loc t s)
    (stores : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (frames : FramesFor (Peers rel spin v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (storesApart : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      Allocation.FreshBlock s.heap block ∧ Policy m footprints ∧ (∀ p, allowed p → PhaseScheduler.Peer.Separate m p) ∧
      ∃ atFT atFS,
        Interleaved.Prefix m.targetProgram m.loc.1 m.cell.location.1 12 (initial t loc old argFT argGT true)
          (PhaseScheduler.entryT m atFT) ∧
        Interleaved.Prefix m.sourceProgram m.loc.1 m.cell.location.1 12 (initial s loc old argFS argGS false)
          (PhaseScheduler.entryS m atFS) ∧
        Readers.ReservedReadersUsing m placesF placesG atFT atFS ∧ OwnersBelow m.owners atFS.nextTag := by
  obtain ⟨block, atFT, atFS, fresh, preT, preS, held, bounded, keep⟩ :=
    Interleaved.Init.literal_alias_prefixes_bounded (programT := programT) (programS := programS)
      (allowed := allowed) (resultRel := Eq) (argFT := argFT) (argFS := argFS)
      (argGT := argGT) (argGS := argGS) related wfT wfS rootT rootS publicByte bounds
      stores otherBlocks
  refine ⟨block, fresh, ⟨?_, pairwise⟩, ?_, atFT, atFS, preT, preS, ⟨held, ?_, ?_⟩, bounded⟩
  · intro j footprint atPeer p member
    obtain ⟨_, _, _, _, _, _, permit⟩ := frames.atPeer atPeer
    obtain ⟨outside, bytePublic⟩ := publicPeers atPeer member
    exact Interleaved.Client.entry_policy fresh (permit p member) outside bytePublic (storesApart atPeer member)
  · intro p hp
    have site := stores p hp
    exact ⟨Nat.ne_of_lt (fresh.above p.location site.allocatedS), otherBlocks p hp,
      (keep p site (otherBlocks p hp)).writable⟩
  · intro p hp
    exact ⟨keep p (sitesF p hp).store (sitesF p hp).separate, (sitesF p hp).separate⟩
  · intro p hp
    exact ⟨keep p (sitesG p hp).store (sitesG p hp).separate, (sitesG p hp).separate⟩

theorem literal_relatedAt {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {depth : Bool} {placesF placesG allowed : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (bodyF : Callee.Read.CallCertificateAt programT programS "f" placesF allowed rel depth)
    (bodyG : Callee.Read.CallCertificateAt programT programS "g" placesG allowed rel depth)
    (childF : depth = true → Callee.Read.ChildCertificate programT programS placesF allowed rel)
    (childG : depth = true → Callee.Read.ChildCertificate programT programS placesG allowed rel)
    (sitesF : ReadSites placesF view owners loc t s) (sitesG : ReadSites placesG view owners loc t s)
    (stores : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (frames : FramesFor (Peers rel spin v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (storesApart : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ ProgramsAt m placesF placesG depth ∧
        RelatedAt m placesF placesG depth spin v w footprints target source := by
  obtain ⟨block, _, policy, sites, _, _, preT, preS, held, _⟩ :=
    literal_frames related wfT wfS rootT rootS publicByte bounds sitesF sitesG stores otherBlocks
      frames publicPeers storesApart pairwise
      (programT := programT) (programS := programS)
  exact ⟨block, policy, ⟨bodyF, bodyG, childF, childG, sites, zero⟩,
    _, _, rfl, rfl, frames, .inl ⟨11, .pair preT preS (.f .dispatch held)⟩⟩

theorem literal_related_with_stores {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {placesF placesG allowed : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (bodyF : Callee.Read.CallCertificateUsing programT programS "f" placesF allowed rel)
    (bodyG : Callee.Read.CallCertificateUsing programT programS "g" placesG allowed rel)
    (sitesF : ReadSites placesF view owners loc t s) (sitesG : ReadSites placesG view owners loc t s)
    (stores : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (frames : FramesFor (Peers rel spin v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (storesApart : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m placesF placesG ∧
        Related m placesF placesG spin v w footprints target source :=
  literal_relatedAt related wfT wfS rootT rootS publicByte bounds bodyF bodyG
    (by intro impossible; cases impossible) (by intro impossible; cases impossible)
    sitesF sitesG stores otherBlocks zero frames publicPeers storesApart pairwise

theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {placesF placesG : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (bodyF : Callee.Read.CallCertificate programT programS "f" placesF rel)
    (bodyG : Callee.Read.CallCertificate programT programS "g" placesG rel)
    (sitesF : ReadSites placesF view owners loc t s) (sitesG : ReadSites placesG view owners loc t s)
    (zero : rel (.integer 0) (.integer 0))
    (frames : FramesFor (Peers rel spin v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1) :
    ∃ block,
      let m := model programT programS (fun _ => False) rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m placesF placesG ∧
        Related m placesF placesG spin v w footprints target source :=
  literal_related_with_stores related wfT wfS rootT rootS publicByte bounds bodyF bodyG sitesF sitesG
    (fun _ no => no.elim) (fun _ no => no.elim) zero frames publicPeers (by intro _ _ _ _ _ _ no; exact no.elim) pairwise

theorem synchronous {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    {i : Nat} {value : Source.Result} {e : Source.Expr}
    (programs : ProgramsAt m placesF placesG depth) (loop : Tables m spin v w)
    (related : RelatedAt m placesF placesG depth spin v w footprints target source)
    (atT : target.threads[i]? = some (.inr value)) (atS : source.threads[i]? = some (.inl e)) : False := by
  obtain ⟨_, found, _⟩ := returnsUsing (Loop.machine loop) (caller programs).returned related atT
  rw [found] at atS
  cases atS

theorem adequacy {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : ProgramsAt m placesF placesG depth) (loop : Tables m spin v w)
    (sim : PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m))
    (relation : sim.related = RelatedAt m placesF placesG depth spin v w footprints)
    (related : sim.related target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source := by
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨schedule, reached, steps, final, aligned, _⟩ := sim.matchSteps related safe run
  rw [relation] at final
  obtain ⟨value, found, observed⟩ := returnsUsing (Loop.machine loop) (caller programs).returned final result
  exact ⟨schedule, reached, value, aligned, steps, found, observed⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
