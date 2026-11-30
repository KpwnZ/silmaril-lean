module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Init

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved

open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer (Policy Related StablePermit pool)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes PoolSimulation)
open Concurrent (PoolSafe PoolSteps FairDiverges)

/-- Derive the paired physical entry invariant and fixed disjointness policy from the literal caller. -/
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
        PrefixPools m peer 12 target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.literal_paired
    related wfT wfS rootT rootS publicByte bound tables argsF argsG writes
    otherBlocks zeroRel script permitT permitS otherRef publicPeer calleeAway

/-- Match the actual selected return and its observation with no extra source completion. -/
theorem match_return {m : Model} {p : Sparse.Place} {target source last : Example18.Pool}
    {is : List Nat} {i : Nat} {v : Source.Result}
    (programs : RelatedPrograms m) (policy : Policy m p)
    (related : RelatedPhysical m p target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : PoolSteps (Scheduled.Step m.targetProgram) target is last)
    (result : last.threads[i]? = some (.inr v)) :
    ∃ js last' w, MatchesSchedule is js ∧
      PoolSteps (Scheduled.Step m.sourceProgram) source js last' ∧
      last'.threads[i]? = some (.inr w) ∧ Observes m i last v last' w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.match_return programs policy related safe run result

/-- Safety, return observations, and fair divergence from literal InitCall on both physical pools. -/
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
        (FairDiverges (Scheduled.Step programT) target → FairDiverges (Scheduled.Step programS) source) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.init_call_adequacy
    related wfT wfS rootT rootS publicByte bound tables argsF argsG writes
    otherBlocks zeroRel script permitT permitS otherRef publicPeer calleeAway safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
