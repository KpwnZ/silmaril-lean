module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes)
open Concurrent (PoolSafe PoolSteps FairDiverges)

theorem literal_related {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (frames : Frames scalarRel footprints (pool (Scheduled.initial t loc old argFT argGT true) peersT)
      (pool (Scheduled.initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint},
      footprints[i]? = some left → footprints[j]? = some right → i ≠ j →
      ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (Scheduled.initial t loc old argFT argGT true) peersT
      let source := pool (Scheduled.initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ RelatedPrograms m ∧ Related m footprints target source := by
  obtain ⟨block, _, _, fresh, preT, preS, reserved⟩ :=
    Interleaved.Init.literal_prefixes related wfT wfS rootT rootS publicByte bound tables
      argsF argsG writes otherBlocks zeroRel
  refine ⟨block, ⟨?_, pairwise⟩, reserved.programs, _, _, rfl, rfl, frames,
    .inl ⟨11, .pair preT preS (.reserved (.call reserved.programs.argsF) reserved.world reserved.site)⟩⟩
  intro j footprint found p member
  obtain ⟨_, _, _, _, _, _, permit⟩ := frames.atPeer found
  obtain ⟨otherRef, visible, calleeAway⟩ := publicPeers found member
  exact Interleaved.Client.entry_policy fresh (permit p member) otherRef visible calleeAway

theorem scheduler_adequacy {m : Model} {footprints : List Footprint} {target source : Example18.Pool}
    (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    PoolSafe (Scheduled.Step m.targetProgram) target ∧
      (∀ {is : List Nat} {last : Example18.Pool} {i : Nat} {v : Source.Result},
        PoolSteps (Scheduled.Step m.targetProgram) target is last →
        last.threads[i]? = some (.inr v) →
        ∃ js last' w, MatchesSchedule is js ∧
          PoolSteps (Scheduled.Step m.sourceProgram) source js last' ∧
          last'.threads[i]? = some (.inr w) ∧ Observes m i last v last' w) ∧
      (FairDiverges (Scheduled.Step m.targetProgram) target → FairDiverges (Scheduled.Step m.sourceProgram) source) := by
  let sim := simulation m footprints programs policy
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨js, last', matched, final, aligned, _⟩ := sim.matchSteps related safe run
  obtain ⟨w, found, observe⟩ := Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.returns final result
  exact ⟨js, last', w, aligned, matched, found, observe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
