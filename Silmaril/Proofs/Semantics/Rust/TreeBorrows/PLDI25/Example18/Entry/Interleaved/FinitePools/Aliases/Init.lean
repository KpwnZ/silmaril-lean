module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Phase
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools (Footprint Policy Frames pool returnsFor)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases
open PhaseScheduler (Model RelatedPrograms)
open Concurrent (PoolSafe)

theorem literal_related {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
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
  obtain ⟨block, _, _, fresh, preT, preS, programs, reserved⟩ :=
    Interleaved.Init.literal_prefixes_with_aliases related wfT wfS rootT rootS publicByte bound tables
      argsF argsG writes otherBlocks zeroRel
  refine ⟨block, ⟨?_, pairwise⟩, programs, _, _, rfl, rfl, frames,
    .inl ⟨11, .pair preT preS (.reserved (.call programs.argsF) reserved)⟩⟩
  intro j footprint found p member
  obtain ⟨_, _, _, _, _, _, permit⟩ := frames.atPeer found
  obtain ⟨otherRef, visible, calleeAway⟩ := publicPeers found member
  exact Interleaved.Client.entry_policy fresh (permit p member) otherRef visible calleeAway

theorem scheduler_adequacy {m : Model} {footprints : List Footprint} {target source : Example18.Pool}
    (programs : RelatedPrograms m) (policy : Policy m footprints)
    (related : Related m footprints target source) (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Adequacy m target source := by
  let sim := simulation m footprints programs policy
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨js, last', matched, final, aligned, _⟩ := sim.matchSteps related safe run
  obtain ⟨w, found, observe⟩ := returnsFor (caller programs) final result
  exact ⟨js, last', w, aligned, matched, found, observe⟩

theorem init_call_adequacy {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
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
      ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (safe : PoolSafe (Scheduled.Step programS) (pool (Scheduled.initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (Scheduled.initial t loc old argFT argGT true) peersT
      let source := pool (Scheduled.initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ RelatedPrograms m ∧ Related m footprints target source ∧ Adequacy m target source := by
  obtain ⟨block, policy, programs, initial⟩ :=
    literal_related related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks zeroRel
      frames publicPeers pairwise
  exact ⟨block, policy, programs, initial, scheduler_adequacy programs policy initial safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases
