module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer (Policy Related StablePermit pool)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes PoolSimulation)
open Concurrent (PoolSafe PoolSteps FairDiverges)

theorem literal_paired {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result} {peer : Sparse.Place} {peerT peerS : Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (script : Related scalarRel peer peerT peerS)
    (permitT : StablePermit peer t) (permitS : StablePermit peer s)
    (otherRef : peer.location.1 ≠ loc.1) (publicPeer : ¬ view.privateAt owners peer.location)
    (calleeAway : ∀ q, allowed q → peer.location.1 ≠ q.location.1) :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (Scheduled.initial t loc old argFT argGT true) peerT
      let source := pool (Scheduled.initial s loc old argFS argGS false) peerS
      Policy m peer ∧ PhaseScheduler.RelatedPrograms m ∧
        PrefixPools m peer 12 target source := by
  obtain ⟨block, atFT, atFS, fresh, preT, preS, reserved⟩ :=
    Init.literal_prefixes related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks zeroRel
  exact ⟨block, Client.entry_policy fresh permitS otherRef publicPeer calleeAway, reserved.programs,
    .pair preT preS (.reserved (.call reserved.programs.argsF) reserved.world reserved.site) script permitT permitS⟩

theorem match_return {m : Model} {p : Sparse.Place} {target source last : Example18.Pool}
    {is : List Nat} {i : Nat} {v : Source.Result}
    (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : PoolSteps (Scheduled.Step m.targetProgram) target is last)
    (result : last.threads[i]? = some (.inr v)) :
    ∃ js last' w, MatchesSchedule is js ∧
      PoolSteps (Scheduled.Step m.sourceProgram) source js last' ∧
      last'.threads[i]? = some (.inr w) ∧ Observes m i last v last' w := by
  let sim := physicalSimulation m p programs policy
  obtain ⟨js, last', matched, final, aligned, _⟩ := sim.matchSteps related safe run
  have length := sim.length final
  have bound := length ▸ (List.getElem?_eq_some_iff.mp result).choose
  obtain ⟨thread, lookup⟩ : ∃ thread, last'.threads[i]? = some thread :=
    ⟨_, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩
  cases thread with
  | inl e => exact (physical_synchronous_returns programs policy final result lookup).elim
  | inr w =>
    have safe' : PoolSafe (Scheduled.Step m.sourceProgram) last' := by
      intro _ _ later _ _ found
      exact safe (Scheduled.Adequacy.append_steps matched later) found
    exact ⟨js, last', w, aligned, matched, lookup, sim.observeResult final safe' result lookup⟩

theorem init_call_adequacy {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result} {peer : Sparse.Place} {peerT peerS : Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (script : Related scalarRel peer peerT peerS)
    (permitT : StablePermit peer t) (permitS : StablePermit peer s)
    (otherRef : peer.location.1 ≠ loc.1) (publicPeer : ¬ view.privateAt owners peer.location)
    (calleeAway : ∀ q, allowed q → peer.location.1 ≠ q.location.1)
    (safe : PoolSafe (Scheduled.Step programS)
      (pool (Scheduled.initial s loc old argFS argGS false) peerS)) :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (Scheduled.initial t loc old argFT argGT true) peerT
      let source := pool (Scheduled.initial s loc old argFS argGS false) peerS
      Policy m peer ∧ PhaseScheduler.RelatedPrograms m ∧
        RelatedPhysical m peer target source ∧
        PoolSafe (Scheduled.Step programT) target ∧
        (∀ {is : List Nat} {last : Example18.Pool} {i : Nat} {v : Source.Result},
          PoolSteps (Scheduled.Step programT) target is last →
          last.threads[i]? = some (.inr v) →
          ∃ js last' w, MatchesSchedule is js ∧
            PoolSteps (Scheduled.Step programS) source js last' ∧
            last'.threads[i]? = some (.inr w) ∧ Observes m i last v last' w) ∧
        (FairDiverges (Scheduled.Step programT) target → FairDiverges (Scheduled.Step programS) source) := by
  obtain ⟨block, policy, programs, paired⟩ :=
    literal_paired related wfT wfS rootT rootS publicByte bound tables argsF argsG writes
      otherBlocks zeroRel script permitT permitS otherRef publicPeer calleeAway
  let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have physical : RelatedPhysical m peer
      (pool (Scheduled.initial t loc old argFT argGT true) peerT)
      (pool (Scheduled.initial s loc old argFS argGS false) peerS) :=
    .inl ⟨11, paired⟩
  let sim := physicalSimulation m peer programs policy
  exact ⟨block, policy, programs, physical, sim.targetSafe physical safe,
    fun run returned => match_return programs policy physical safe run returned,
    sim.matchFairDivergence physical safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation
