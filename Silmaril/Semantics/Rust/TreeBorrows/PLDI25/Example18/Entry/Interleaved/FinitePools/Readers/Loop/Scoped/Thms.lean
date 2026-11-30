module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped

open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (model initial)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule)
open Concurrent (PoolSafe ScheduledRun)

/-- Every target step of the scoped f phase has exactly the planned
physical successor and has a single matching source selection. -/
theorem scoped_advance {m : Model} {placesF placesG : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m placesF placesG)
    (phase : Local m placesF placesG t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m placesF placesG t.2 s.2 eT eS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.advance programs phase runT runS

/-- The physical caller using the single-slot safety obtained by replay
from its actual source pool. The scoped f steps never stutter. -/
theorem physical_caller {m : Model} {placesF placesG : Sparse.Place → Prop} (programs : Programs m placesF placesG) :
    PhysicalCaller m (Phase m placesF placesG) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.caller programs

/-- The literal aliased InitCall has the checked twelve-step entry frame
for the scoped caller and the original fixed peers. -/
theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {placesF placesG allowed : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (bodyF : EntryBodies programT programS argFT argFS rel)
    (child : Callee.Read.ChildCertificate programT programS placesF allowed rel)
    (bodyG : GCertificate programT programS argGT argGS placesG allowed rel)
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
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.literal_related
    related wfT wfS rootT rootS publicByte bounds bodyF child bodyG sitesF sitesG stores otherBlocks zero
    frames publicPeers storesApart pairwise

@[expose] def simulation (m : Model) (placesF placesG : Sparse.Place → Prop)
    (spin : Sparse.Place) (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : Programs m placesF placesG) (loop : Tables m spin v w) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysical m (Peers m.scalarRel spin v w) (Phase m placesF placesG) (fun _ => True) footprints
    (ready := fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.machine loop)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.physical_admission)
    (physical_caller programs) policy

/-- Physical source safety yields target safety, matched returns, and fair
divergence transfer for the scoped caller and certified looping peers. -/
theorem scheduler_adequacy {m : Model} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m placesF placesG) (loop : Tables m spin v w) (policy : Policy m footprints)
    (related : Related m placesF placesG spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.scheduler_adequacy programs loop policy related safe

/-- Literal aliased InitCall with a scoped f and the fixed peer table.
The source safety premise is at the original physical pool. -/
theorem init_call_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {placesF placesG allowed : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (bodyF : EntryBodies programT programS argFT argFS rel)
    (child : Callee.Read.ChildCertificate programT programS placesF allowed rel)
    (bodyG : GCertificate programT programS argGT argGS placesG allowed rel)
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
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1)
    (spinT : programT "spin" = some (fn spin v))
    (spinS : programS "spin" = some (fn spin w)) (spinValues : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      Aliases.Adequacy m (pool (initial t loc old argFT argGT true) peersT)
        (pool (initial s loc old argFS argGS false) peersS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.init_call_adequacy
    related wfT wfS rootT rootS publicByte bounds bodyF child bodyG sitesF sitesG stores otherBlocks zero
    frames publicPeers storesApart pairwise spinT spinS spinValues safe

/-- Match actual fair schedules using the existing contiguous-round
alignment. The peer loop can continue after the caller returns. -/
theorem match_fair_rounds {m : Model} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m placesF placesG) (loop : Tables m spin v w) (policy : Policy m footprints)
    (related : Related m placesF placesG spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : ScheduledRun (Scheduled.Step m.targetProgram) target) (fair : run.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, Related m placesF placesG spin v w footprints (run.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.match_fair_rounds programs loop policy related safe run fair

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
