module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Admission
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Footprint Policy FramesFor KeepsOthers pool simulationUsing)
open Example18.Entry.Interleaved.FinitePools.Readers (Phase Programs)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop
open Scheduled (model initial)
open Scheduled.Read (PublicRead ReaderTables installReaders)
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule physicalRank)
open Concurrent (PoolStep PoolSteps PoolSafe ScheduledRun)

@[expose] def simulation (m : Model) (pF pG p : Sparse.Place) (v w : Sparse.Scalar)
    (footprints : List Footprint) (readers : Programs m pF pG) (loop : Tables m p v w)
    (policy : Policy m footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationUsing m (Peers m.scalarRel p v w) (Phase m pF pG) CallerCode footprints
    (by exact machine loop) (by exact admission readers.source) (by exact Readers.caller readers) policy

theorem match_step {m : Model} {pF pG p : Sparse.Place} {v w : Sparse.Scalar}
    {footprints : List Footprint} {target source next : Pool} {i : Nat}
    (readers : Programs m pF pG) (loop : Tables m p v w) (policy : Policy m footprints)
    (related : Related m pF pG p v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (step : PoolStep (Scheduled.Step m.targetProgram) target i next) :
    ∃ n last, PoolSteps (Scheduled.Step m.sourceProgram) source (List.replicate n i) last ∧
      Related m pF pG p v w footprints next last ∧ KeepsOthers footprints i target source next last ∧
      (n = 0 → physicalRank next i < physicalRank target i) :=
  match_stepUsing (machine loop) (admission readers.source) (Readers.caller readers) policy related (fun _ => safe) step

theorem synchronous_returns {m : Model} {pF pG p : Sparse.Place} {v w : Sparse.Scalar}
    {footprints : List Footprint} (readers : Programs m pF pG) (loop : Tables m p v w)
    (policy : Policy m footprints) :
    (simulation m pF pG p v w footprints readers loop policy).SynchronousReturns := by
  intro t s i value e related atT atS
  obtain ⟨_, found, _⟩ := returnsUsing (machine loop) (Readers.caller readers).returned related atT
  rw [found] at atS
  cases atS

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
  (simulation m pF pG p v w footprints readers loop policy).matchFairRounds
    (synchronous_returns readers loop policy) related safe run fair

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
        Related m pF pG p v w footprints target source := by
  obtain ⟨block, policy, readers, atEntry⟩ :=
    Readers.literal_relatedUsing (programT := install programT p v) (programS := install programS p w)
      (grammar := CallerCode) related wfT wfS rootT rootS publicByte bounds readerF readerG zero
      frames publicPeers pairwise
  refine ⟨block, policy, readers, ⟨?_, ?_, values⟩, atEntry⟩ <;> rfl

/-- Complete the selected caller by its own finite rank. Peers can have
infinite behavior and are left at their original expressions. -/
theorem finish_caller {program : OpenCall.Program} {pF pG : Sparse.Place} {target : Pool} {thread : Thread}
    (tables : ReaderTables program pF pG) (code : CallerCode target)
    (safe : PoolSafe (Scheduled.Step program) target) (atCaller : target.threads[0]? = some thread) :
    ∃ n last v, PoolSteps (Scheduled.Step program) target (List.replicate n 0) last ∧
      last.threads[0]? = some (.inr v) ∧ ∀ i, i ≠ 0 → last.threads[i]? = target.threads[i]? := by
  cases thread with
  | inr v => exact ⟨0, target, v, .refl, atCaller, fun _ _ => rfl⟩
  | inl e =>
    obtain ⟨next, state, edge⟩ := safe .refl atCaller
    let after := target.replace 0 next state
    have step : PoolStep (Scheduled.Step program) target 0 after := .run atCaller edge
    have found : after.threads[0]? = some next := replace_selected atCaller
    have shorter := (Scheduled.Read.finite_step tables (code atCaller) edge).2
    have decreases : (after.threads[0]?.map Scheduled.Read.threadRank).getD 0 <
        (target.threads[0]?.map Scheduled.Read.threadRank).getD 0 := by
      simp only [found, atCaller, Option.map_some, Option.getD_some]
      change Scheduled.Read.threadRank next < Scheduled.Read.codeRank e
      omega
    obtain ⟨n, last, v, run, ret, peers⟩ :=
      finish_caller tables (caller_closes tables code (.cons step .refl))
        (by intro _ _ run _ _ lookup; exact safe (.cons step run) lookup) found
    exact ⟨n + 1, last, v, .cons step run, ret, fun i apart =>
      (peers i apart).trans (replace_other apart)⟩
termination_by (target.threads[0]?.map Scheduled.Read.threadRank).getD 0
decreasing_by exact decreases

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop
