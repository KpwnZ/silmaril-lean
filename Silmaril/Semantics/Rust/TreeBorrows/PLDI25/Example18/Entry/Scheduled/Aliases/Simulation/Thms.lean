module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Simulation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

open PhaseScheduler (entryT entryS runtimePool)
open Concurrent (PoolSafe)

/-- Transfer safety, every target return, and fair divergence from the literal
one-slot aliased InitCall pools. The checked entry retains the ordered old
descendants and reaches the alias-aware Reserved phase. -/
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
      Refinement m target source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.init_call_refines_with_aliases
    related wfT wfS rootT rootS publicByte bounds tables argsF argsG writes otherBlocks zeroRel safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
