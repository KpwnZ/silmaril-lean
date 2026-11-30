module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Footprint Frames FramesFor RelatedUsing Policy pool simulationWith)
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers
open Example18.Entry.Scheduled (model initial)
open Example18.Entry.Scheduled.Read (PublicRead FinitePoolCode installReaders)
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes)
open Concurrent (PoolSafe)

@[expose] def simulation (m : Model) (pF pG : Sparse.Place) (footprints : List Footprint)
    (programs : Programs m pF pG) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationWith m (Phase m pF pG) FinitePoolCode footprints (by exact admission programs.source) (by exact caller programs) policy

theorem literal_relatedUsing {peerRel : Footprint → Thread → Thread → Prop} {grammar : Pool → Prop}
    {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zero : rel (.integer 0) (.integer 0))
    (frames : FramesFor peerRel footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model (installReaders programT pF pG) (installReaders programS pF pG) (fun _ => False)
        rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m pF pG ∧ RelatedUsing m peerRel (Phase m pF pG) grammar footprints target source := by
  obtain ⟨block, _, _, fresh, preT, preS, held, keep⟩ :=
    Interleaved.Init.literal_alias_prefixes (programT := installReaders programT pF pG)
      (programS := installReaders programS pF pG) (allowed := fun _ => False) (resultRel := Eq)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS publicByte bounds (fun _ no => no.elim) (fun _ no => no.elim)
  refine ⟨block, ⟨?_, pairwise⟩,
    ⟨Scheduled.Read.installed_tables programT pF pG, Scheduled.Read.installed_tables programS pF pG,
      fun _ no => no.elim, zero⟩,
    _, _, rfl, rfl, frames, .inl ⟨11, .pair preT preS
      (.f .dispatch ⟨held,
        fun p equal => equal.symm ▸ ⟨keep pF readerF.store readerF.separate, readerF.separate⟩,
        fun p equal => equal.symm ▸ ⟨keep pG readerG.store readerG.separate, readerG.separate⟩⟩)⟩⟩
  intro j footprint atPeer p member
  obtain ⟨_, _, _, _, _, _, permit⟩ := frames.atPeer atPeer
  obtain ⟨outside, publicByte⟩ := publicPeers atPeer member
  exact Interleaved.Client.entry_policy fresh (permit p member) outside publicByte (fun _ never => never.elim)

theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zero : rel (.integer 0) (.integer 0))
    (frames : Frames rel footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model (installReaders programT pF pG) (installReaders programS pF pG) (fun _ => False)
        rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m pF pG ∧ Related m pF pG footprints target source :=
  literal_relatedUsing related wfT wfS rootT rootS publicByte bounds readerF readerG zero frames publicPeers pairwise

theorem scheduler_adequacy {m : Model} {pF pG : Sparse.Place} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m pF pG) (policy : Policy m footprints)
    (related : Related m pF pG footprints target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Example18.Entry.Interleaved.FinitePools.Aliases.Adequacy m target source := by
  let sim := simulation m pF pG footprints programs policy
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨js, last', matched, final, aligned, _⟩ := sim.matchSteps related safe run
  obtain ⟨w, found, observe⟩ := FinitePools.returnsWith (caller programs).returned final result
  exact ⟨js, last', w, aligned, matched, found, observe⟩

theorem finish_caller {program : OpenCall.Program} {pF pG : Sparse.Place} {target : Pool} {thread : Thread}
    (tables : Scheduled.Read.ReaderTables program pF pG) (code : FinitePoolCode target)
    (safe : PoolSafe (Scheduled.Step program) target) (atCaller : target.threads[0]? = some thread) :
    ∃ schedule last v, Concurrent.PoolSteps (Scheduled.Step program) target schedule last ∧
      last.threads[0]? = some (.inr v) := by
  cases thread with
  | inr v => exact ⟨[], target, v, .refl, atCaller⟩
  | inl e =>
    obtain ⟨next, state, effect⟩ := safe .refl atCaller
    let after := target.replace 0 next state
    have one : Concurrent.PoolStep (Scheduled.Step program) target 0 after := .run atCaller effect
    obtain ⟨code', rank⟩ := Scheduled.Read.finite_pool_run tables code (.cons one .refl)
    have atNext : after.threads[0]? = some next :=
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp atCaller).1
    have decrease : Scheduled.Read.poolRank after < Scheduled.Read.poolRank target := by
      change Scheduled.Read.poolRank after + 1 = Scheduled.Read.poolRank target at rank
      omega
    obtain ⟨schedule, final, v, tail, result⟩ :=
      finish_caller tables code' (by intro _ _ reach _ _ lookup; exact safe (.cons one reach) lookup) atNext
    exact ⟨0 :: schedule, final, v, .cons one tail, result⟩
termination_by Scheduled.Read.poolRank target
decreasing_by exact decrease

theorem init_call_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zero : rel (.integer 0) (.integer 0))
    (frames : Frames rel footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (safe : PoolSafe (Scheduled.Step (installReaders programS pF pG))
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model (installReaders programT pF pG) (installReaders programS pF pG) (fun _ => False)
        rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Example18.Entry.Interleaved.FinitePools.Aliases.Adequacy m target source := by
  obtain ⟨block, policy, programs, init⟩ :=
    literal_related (programT := programT) (argFT := argFT) (argGT := argGT)
      related wfT wfS rootT rootS publicByte bounds readerF readerG zero frames publicPeers pairwise
  exact ⟨block, scheduler_adequacy programs policy init safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
