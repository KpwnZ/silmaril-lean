module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Init.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryReplay

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans mask)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

private theorem initial_view (site : Site) (plans : Plans) (main : PhaseScheduler.Slot) (peers : List Thread) :
    mask plans (park site (pool main peers)) =
      pool main ((mask plans (park site (pool main peers))).threads.drop 1) := by
  let shadow := mask plans (park site (pool main peers))
  have head : shadow.threads[0]? = some main.1 :=
    ordinary_lookup rfl (Nat.zero_ne_add_one _)
  have shape : shadow.threads = main.1 :: shadow.threads.drop 1 := by
    cases h : shadow.threads with
    | nil => rw [h] at head; cases head
    | cons a rest =>
      rw [h] at head
      cases Option.some.inj head
      rfl
  exact congrArg (fun threads => (⟨threads, main.2⟩ : Pool)) shape

theorem literal_framed {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {site : Site} {footprints : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (frames : Frames scalarRel footprints
      (mask plans (park site (pool (Scheduled.initial t loc old argFT argGT true) peersT)))
      (mask plans (park site (pool (Scheduled.initial s loc old argFS argGS false) peersS))))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left → footprints[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (Scheduled.initial t loc old argFT argGT true) peersT
      let source := pool (Scheduled.initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ PhaseScheduler.RelatedPrograms m ∧
        Aliases.Related m footprints (mask plans (park site target)) (mask plans (park site source)) := by
  let target := pool (Scheduled.initial t loc old argFT argGT true) peersT
  let source := pool (Scheduled.initial s loc old argFS argGS false) peersS
  have targetView := initial_view site plans (Scheduled.initial t loc old argFT argGT true) peersT
  have sourceView := initial_view site plans (Scheduled.initial s loc old argFS argGS false) peersS
  change Frames scalarRel footprints (mask plans (park site target)) (mask plans (park site source)) at frames
  rw [targetView, sourceView] at frames
  obtain ⟨block, policy, caller, framed⟩ :=
    Aliases.literal_related related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks
      zeroRel frames publicPeers pairwise
  refine ⟨block, policy, caller, ?_⟩
  change Aliases.Related _ _ (mask plans (park site target)) (mask plans (park site source))
  rw [targetView, sourceView]
  exact framed

theorem literal_related {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result}
    {site : Site} {footprints : List Footprint} {plans : Plans} {peersT peersS : List Thread}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (targetFree : programT "spin" = none) (sourceFree : programS "spin" = none)
    (values : scalarRel site.targetValue site.sourceValue)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (peers : InitialPeers scalarRel site footprints plans
      (pool (Scheduled.initial t loc old argFT argGT true) peersT)
      (pool (Scheduled.initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left → footprints[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := pool (Scheduled.initial t loc old argFT argGT true) peersT
      let source := pool (Scheduled.initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m site ∧ Related m site footprints plans target source := by
  obtain ⟨block, policy, caller, framed⟩ :=
    literal_framed related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks zeroRel
      peers.frames publicPeers pairwise
  refine ⟨block, policy, ⟨caller, targetFree, sourceFree, values⟩,
    ⟨⟨peers.length, framed, ?_⟩, peers.loopPlace, peers.loopOrdinary, peers.loop⟩⟩
  intro j plan atPlan
  obtain ⟨split, codeT, codeS, parent, child⟩ := peers.pending atPlan
  exact ⟨split, codeT, codeS, parent, child⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
