module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open Entry (RootWithAliases OwnersBelow)
open Scheduled (model initial)
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule)
open Concurrent (PoolSafe ScheduledRun)

/-- Fixed-slot simulation with related finite read bodies at both call
sites and the same genuine recursive peer as the single-read adapter. -/
@[expose] def simulationAt (m : Model) (placesF placesG : Sparse.Place → Prop) (depth : Bool)
    (spin : Sparse.Place)
    (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : ProgramsAt m placesF placesG depth) (loop : Tables m spin v w) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationUsing m (Peers m.scalarRel spin v w) (PhaseAt m placesF placesG depth) (CallerCodeAt depth) footprints
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.machine loop)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.admission programs)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.caller programs)
    policy

@[expose] def simulation (m : Model) (placesF placesG : Sparse.Place → Prop) (spin : Sparse.Place)
    (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : Programs m placesF placesG) (loop : Tables m spin v w) (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationAt m placesF placesG false spin v w footprints programs loop policy

/-- From actual aliased InitCall, derive the entry and per-site read frames
used by the fixed no-fork physical pool simulation. -/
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
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.literal_related
    related wfT wfS rootT rootS publicByte bounds bodyF bodyG sitesF sitesG zero frames publicPeers pairwise

/-- Certify the literal aliased entry with both public store sites and
public read sites. The existing fixed pool policy separates callee store
blocks from peer footprints. Read sites can overlap either family. -/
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
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.literal_related_with_stores
    related wfT wfS rootT rootS publicByte bounds bodyF bodyG sitesF sitesG stores otherBlocks zero frames publicPeers
    storesApart pairwise

/-- The actual entry handoff for bodies admitting one ordinary nested
call, with a separate certificate for the child's table entry. -/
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
        RelatedAt m placesF placesG depth spin v w footprints target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.literal_relatedAt
    related wfT wfS rootT rootS publicByte bounds bodyF bodyG childF childG sitesF sitesG stores otherBlocks zero
    frames publicPeers storesApart pairwise

/-- The exact peer-byte condition for a callee overwrite to satisfy the
fixed pool's footprint equality. The borrow tree is unchanged. -/
theorem overwrite_keeps_iff {p : Sparse.Place} {state : Sparse.State}
    {loc : Location} {value : Sparse.Scalar} :
    PhaseScheduler.Peer.Keeps p state (OpenCall.overwrite state loc value) ↔
      p.location ≠ loc ∨ state.heap p.location = some value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.overwrite_keeps_iff

/-- Allocation and fixed-point permits survive a public callee overwrite,
including at the overwritten byte. -/
theorem preserve_peer_permits {m : Model} {t s t' s' : Sparse.State}
    (effect : Callee.Read.AccessEffect m.allowed m.scalarRel t s t' s')
    {p : Sparse.Place} (target : PhaseScheduler.Peer.StablePermit p t) (source : PhaseScheduler.Peer.StablePermit p s) :
    PhaseScheduler.Peer.StablePermit p t' ∧ PhaseScheduler.Peer.StablePermit p s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.preserve_peer_permits
    effect target source

/-- From the physical source safety premise, derive target safety,
matching return observations, and fair divergence transfer. -/
theorem scheduler_adequacy {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : ProgramsAt m placesF placesG depth) (loop : Tables m spin v w) (policy : Policy m footprints)
    (related : RelatedAt m placesF placesG depth spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Example18.Entry.Interleaved.FinitePools.Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.adequacy
    programs loop (simulationAt m placesF placesG depth spin v w footprints programs loop policy) rfl related safe

/-- Match an actual fair target run starting with the checked body/world
relation. Each source round uses the aligned target selection indices. -/
theorem match_fair_rounds {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : ProgramsAt m placesF placesG depth) (loop : Tables m spin v w) (policy : Policy m footprints)
    (related : RelatedAt m placesF placesG depth spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : ScheduledRun (Scheduled.Step m.targetProgram) target) (fair : run.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, RelatedAt m placesF placesG depth spin v w footprints (run.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n) :=
  (simulationAt m placesF placesG depth spin v w footprints programs loop policy).matchFairRounds
    (fun rel atT atS =>
      Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.synchronous
        programs loop rel atT atS) related safe run fair

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
