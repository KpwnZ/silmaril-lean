module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.InitCall

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

theorem init_call_adequacy {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : Entry.RootReferent t loc old) (rootS : Entry.RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : Entry.OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    ∃ block atFT atFS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix programT 12 target (PhaseScheduler.entryT m atFT) ∧
      Prefix programS 12 source (PhaseScheduler.entryS m atFS) ∧
      Reserved m atFT atFS ∧
      (Concurrent.PoolSafe (Activation.Step programS)
        (PhaseScheduler.runtimePool (PhaseScheduler.entryS m atFS)) → Refinement m target source) := by
  obtain ⟨block, atFT, atFS, runT, runS, framed, _, _, _, _, site, fresh, frameT, frameS⟩ :=
    Entry.Allocation.init_allocate_retag (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS
  let m := model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have world : Callee.World allowed scalarRel m.view m.owners m.call m.tag m.cell.location
      loc (.reserved false) atFT atFS := by
    refine ⟨framed, ?_⟩
    intro p permitted
    exact Entry.public_store_after_entry wfT wfS fresh frameT frameS
      (otherBlocks p permitted) (writes p permitted)
  have reserved : Reserved m atFT atFS := ⟨⟨tables, argsF, argsG, otherBlocks, zeroRel⟩, world, site⟩
  have target : Prefix programT 12 (initial t loc old argFT argGT true) (PhaseScheduler.entryT m atFT) :=
    of_steps runT rfl
  have source : Prefix programS 12 (initial s loc old argFS argGS false) (PhaseScheduler.entryS m atFS) :=
    of_steps runS rfl
  exact ⟨block, atFT, atFS, target, source, reserved,
    Adequacy.prefix_adequacy target source reserved⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.InitCall
