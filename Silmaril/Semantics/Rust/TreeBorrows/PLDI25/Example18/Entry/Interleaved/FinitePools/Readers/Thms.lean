module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.ReadStep
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Init

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (model initial)
open Example18.Entry.Scheduled.Read (PublicRead ReaderTables FinitePoolCode installReaders)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes)
open Concurrent (PoolSafe)
open OpenCall (overwrite)

/-- The existing fixed-pool scheduler with reader-aware source admission and caller phases. -/
@[expose] def simulation (m : Model) (pF pG : Sparse.Place) (footprints : List Footprint)
    (programs : Programs m pF pG) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationWith m (Phase m pF pG) FinitePoolCode footprints
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.admission programs.source)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.caller programs) policy

/-- An allocated paired overwrite preserves a certified read site, including when it writes the read byte. -/
theorem overwrite_read {view : HeapletView} {owners : CallMap} {loc : Location} {read peer : Sparse.Place}
    {t s : Sparse.State} {v w oldT oldS : Sparse.Scalar}
    (oldTarget : t.heap peer.location = some oldT) (oldSource : s.heap peer.location = some oldS)
    (ready : PublicRead view owners loc t s read) :
    PublicRead view owners loc (overwrite t peer.location v) (overwrite s peer.location w) read :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.overwrite_read
    oldTarget oldSource ready

/-- Project actual physical source safety to the chosen caller slot, with exact post-entry step coverage. -/
theorem singleton_safe {program : OpenCall.Program} {pF pG : Sparse.Place} {source : Pool}
    {i : Nat} {thread : Thread}
    (tables : ReaderTables program pF pG) (code : FinitePoolCode source)
    (safe : PoolSafe (Scheduled.Step program) source) (lookup : source.threads[i]? = some thread) :
    PoolSafe (Activation.Step program) (runtimePool (thread, source.state)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.singleton_safe
    tables code safe lookup

/-- Certify the twelve paired entry steps and derive their live reader phase and peer policy. -/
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
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.literal_related
    related wfT wfS rootT rootS publicByte bounds readerF readerG zero frames publicPeers pairwise

/-- Transfer safety and every physical slot return from the related fixed pools. -/
theorem scheduler_adequacy {m : Model} {pF pG : Sparse.Place} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m pF pG) (policy : Policy m footprints)
    (related : Related m pF pG footprints target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Example18.Entry.Interleaved.FinitePools.Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.scheduler_adequacy
    programs policy related safe

/-- In an admitted safe pool, choosing slot zero until it returns consumes its finite rank. -/
theorem finish_caller {program : OpenCall.Program} {pF pG : Sparse.Place} {target : Pool} {thread : Thread}
    (tables : Scheduled.Read.ReaderTables program pF pG) (code : FinitePoolCode target)
    (safe : PoolSafe (Scheduled.Step program) target) (atCaller : target.threads[0]? = some thread) :
    ∃ schedule last v, Concurrent.PoolSteps (Scheduled.Step program) target schedule last ∧
      last.threads[0]? = some (.inr v) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.finish_caller
    tables code safe atCaller

/-- Transfer safety and matching returns from the literal aliased InitCall pools with the two readers installed. -/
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
      Example18.Entry.Interleaved.FinitePools.Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.init_call_adequacy
    related wfT wfS rootT rootS publicByte bounds readerF readerG zero frames publicPeers pairwise safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
