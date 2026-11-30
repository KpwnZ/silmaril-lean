module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Simulation
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Witness
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop

open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (model initial)
open Example18.Entry.Scheduled.Read (PublicRead ReaderTables installReaders)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule physicalRank)
open OpenCall (Program overwrite)
open Concurrent (PoolStep PoolSteps PoolSafe ScheduledRun FairDiverges)

/-- Exact local spin edges and inversions, independent of a caller. -/
theorem dispatch {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    (installed : program "spin" = some (fn p v)) (s : Sparse.State) :
    Scheduled.Step program s call (.inl (body p v)) s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.dispatch installed s

theorem dispatch_inv {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s s' : Sparse.State} {next : Thread}
    (installed : program "spin" = some (fn p v))
    (step : Scheduled.Step program s call next s') :
    next = .inl (body p v) ∧ s' = s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.dispatch_inv installed step

theorem store {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (permit : PhaseScheduler.Peer.Permit p s) :
    Scheduled.Step program s (body p v) (.inl discard) (overwrite s p.location v) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.store permit

theorem store_inv {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s s' : Sparse.State} {next : Thread} (permit : PhaseScheduler.Peer.Permit p s)
    (step : Scheduled.Step program s (body p v) next s') :
    next = .inl discard ∧ s' = overwrite s p.location v :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.store_inv permit step

theorem bind {program : Program} (s : Sparse.State) :
    Scheduled.Step program s discard (.inl call) s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.bind s

theorem bind_inv {program : Program} {s s' : Sparse.State} {next : Thread}
    (step : Scheduled.Step program s discard next s') :
    next = .inl call ∧ s' = s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.bind_inv step

/-- The reader caller paired with the fixed peer machine. Recursive peer
reductions each consume a source step, so only unmatched selections
are subject to the stuttering rank. -/
@[expose] def simulation (m : Model) (pF pG p : Sparse.Place) (v w : Sparse.Scalar)
    (footprints : List Footprint) (readers : Programs m pF pG) (loop : Tables m p v w)
    (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationUsing m (Peers m.scalarRel p v w) (Phase m pF pG) CallerCode footprints
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.machine loop)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.admission readers.source)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.caller readers) policy

/-- Derive the physical reader relation and the fixed peer policy at literal aliased InitCall. -/
theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {pF pG p : Sparse.Place} {v w : Sparse.Scalar}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zero : rel (.integer 0) (.integer 0)) (values : rel v w)
    (frames : FramesFor (Peers rel p v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1) :
    ∃ block,
      let m := model (installReaders (install programT p v) pF pG) (installReaders (install programS p w) pF pG)
        (fun _ => False) rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m pF pG ∧ Tables m p v w ∧
        Related m pF pG p v w footprints target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.literal_related
    related wfT wfS rootT rootS publicByte bounds readerF readerG zero values frames publicPeers pairwise

/-- Match an actual target selection at its physical slot, retaining the
reader phase and every unselected peer's footprint. -/
theorem match_step {m : Model} {pF pG p : Sparse.Place} {v w : Sparse.Scalar}
    {footprints : List Footprint} {target source next : Pool} {i : Nat}
    (readers : Programs m pF pG) (loop : Tables m p v w) (policy : Policy m footprints)
    (related : Related m pF pG p v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (step : PoolStep (Scheduled.Step m.targetProgram) target i next) :
    ∃ n last, PoolSteps (Scheduled.Step m.sourceProgram) source (List.replicate n i) last ∧
      Related m pF pG p v w footprints next last ∧ KeepsOthers footprints i target source next last ∧
      (n = 0 → physicalRank next i < physicalRank target i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.match_step
    readers loop policy related safe step

/-- Match any actual fair target run. Each nonempty source round covers its
active slots and matches a contiguous, nonempty interval of target rounds. -/
theorem match_fair_rounds {m : Model} {pF pG p : Sparse.Place} {v w : Sparse.Scalar}
    {footprints : List Footprint} {target source : Pool}
    (readers : Programs m pF pG) (loop : Tables m p v w) (policy : Policy m footprints)
    (related : Related m pF pG p v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : ScheduledRun (Scheduled.Step m.targetProgram) target) (fair : run.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, Related m pF pG p v w footprints (run.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.match_fair_rounds
    readers loop policy related safe run fair

/-- Run only the finite caller to its result while retaining the peer expressions. -/
theorem finish_caller {program : OpenCall.Program} {pF pG : Sparse.Place} {target : Pool} {thread : Thread}
    (tables : ReaderTables program pF pG) (code : CallerCode target)
    (safe : PoolSafe (Scheduled.Step program) target) (atCaller : target.threads[0]? = some thread) :
    ∃ n last v, PoolSteps (Scheduled.Step program) target (List.replicate n 0) last ∧
      last.threads[0]? = some (.inr v) ∧ ∀ i, i ≠ 0 → last.threads[i]? = target.threads[i]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.finish_caller
    tables code safe atCaller

/-- One actual recursive peer cycle writes its certified byte and returns to dispatch. -/
theorem cycle_at {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State} {main : Thread}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s) :
    PoolSteps (Scheduled.Step program) (pool (main, s) [.inl call]) [1, 1, 1]
      (pool (main, overwrite s p.location v) [.inl call]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.cycle_at
    installed permit

/-- With the stored value already present, all continuations of the parked loop are safe. -/
theorem parked_safe {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s)
    (current : s.heap p.location = some v) : PoolSafe (Scheduled.Step program) (parked s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.parked_safe
    installed permit current

/-- Extend a concrete finite prefix with a first full peer cycle and infinitely many fair cycles. -/
theorem fair_after_prefix {program : Program} {p : Sparse.Place} {v : Sparse.Scalar}
    {s : Sparse.State} {first : Pool} {schedule : List Nat}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s)
    (pre : PoolSteps (Scheduled.Step program) first schedule (parked s))
    (coverage : ∀ i, first.Active i → i ∈ schedule ++ [1, 1, 1]) :
    FairDiverges (Scheduled.Step program) first :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.fair_after_prefix
    installed permit pre coverage

/-- A certified peer with the caller already returned has an actual fair infinite run. -/
theorem parked_fair {program : Program} {p : Sparse.Place} {v : Sparse.Scalar} {s : Sparse.State}
    (installed : program "spin" = some (fn p v)) (permit : StablePermit p s) :
    FairDiverges (Scheduled.Step program) (parked s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.parked_fair
    installed permit

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop
