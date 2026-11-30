module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open PhaseScheduler (entryT entryS runtimePool RelatedPrograms)
open Concurrent (PoolSafe)

theorem init_call_refines_with_aliases {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step programS) (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix programT 12 target (entryT m atFT) ∧
      Prefix programS 12 source (entryS m atFS) ∧
      RetagReplay t atFT loc old m.via m.call ∧ RetagReplay s atFS loc old m.via m.call ∧
      PhaseScheduler.Aliases.Reserved m atFT atFS ∧
      Refinement m target source := by
  obtain ⟨block, atFT, atFS, runT, runS, framed, wfEntryT, cleanup, _, _, replayT, replayS,
    shapeT, shapeS, fresh, outsideT, outsideS⟩ :=
    Allocation.init_allocate_retag_with_aliases (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS
  let m := model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have target : Prefix programT 12 (initial t loc old argFT argGT true) (entryT m atFT) := of_steps runT rfl
  have source : Prefix programS 12 (initial s loc old argFS argGS false) (entryS m atFS) := of_steps runS rfl
  have programs : RelatedPrograms m := ⟨tables, argsF, argsG, otherBlocks, zeroRel⟩
  have sourceSafe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool (entryS m atFS)) :=
    source_handoff_safe programs source safe
  have held : PhaseScheduler.Aliases.Reserved m atFT atFS :=
    ⟨⟨framed, fun p allowed => public_store_after_entry wfT wfS fresh outsideT outsideS
      (otherBlocks p allowed) (writes p allowed)⟩, wfEntryT, rfl, cleanup, shapeT, shapeS⟩
  have initialPhase : PhaseScheduler.Aliases.Phase m (entryT m atFT) (entryS m atFS) :=
    .reserved (.call argsF) held
  exact ⟨block, atFT, atFS, target, source, replayT, replayS, held,
    Adequacy.prefix_adequacy_of_post_entry target source sourceSafe
      (PhaseScheduler.Aliases.scheduler_adequacy programs initialPhase sourceSafe)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases
