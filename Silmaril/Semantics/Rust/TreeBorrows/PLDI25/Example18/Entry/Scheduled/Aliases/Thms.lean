module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

open PhaseScheduler (runtimePool)
open Concurrent (LocalSteps PoolSafe)

/-- Transport target well-formedness, local cleanup and the ordered aliased
retag allocation along a callee run that preserves its caller. -/
theorem preserve_alias_caller {program : OpenCall.Program} {view : HeapletView} {owners : CallMap}
    {t s t' s' : Sparse.State} {loc : Location} {cell : Sparse.Place}
    {root via : Sparse.NumericTag} {call : CallId} {n : Nat} {first last : Thread}
    (wf : Source.StateWF t) (run : LocalSteps (Activation.Step program) n first t last t')
    (kept : OpenCall.PreservesCaller view owners loc t s t' s')
    (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (targetCousins : Activation.CousinAllocation t loc root via call)
    (sourceCousins : Activation.CousinAllocation s loc root via call) :
    Source.StateWF t' ∧ LocalCleanup t' s' loc cell.location cell.tag ∧
      Activation.CousinAllocation t' loc root via call ∧ Activation.CousinAllocation s' loc root via call :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.preserve_alias_caller
    wf run kept cleanup targetCousins sourceCousins

/-- Carry a permitted disjoint public store across the exact paired cousin updates. -/
theorem preserve_public_store {m : PhaseScheduler.Model} {t s : Sparse.State} {p : Sparse.Place}
    (store : Callee.PublicStore m.view m.owners m.loc t s p)
    (outside : p.location.1 ≠ m.loc.1) :
    Callee.PublicStore m.activeView m.owners m.loc
      (Activation.activatedCousinState t m.loc m.root m.via 0)
      (Activation.activatedCousinState s m.loc m.root m.via 10) p :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.preserve_public_store store outside

/-- Run the literal one-slot InitCall prefix with a genuinely nonempty old alias forest,
return from the related finite call to `f`, and reach Active before `g`. The source
safety premise is at InitCall in the combined runtime. -/
theorem init_call_to_active_with_aliases {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (existing : ∃ r cousin tail, s.blocks loc.1 = some (r :: cousin :: tail))
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (installedF : ∃ fn, programS "f" = some fn)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step programS) (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS afterFT afterFS activeT activeS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      AliasedActivationRun m t s atFT atFS afterFT afterFS activeT activeS :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.init_call_to_active_with_aliases
    related wfT wfS rootT rootS existing publicByte bounds tables argsF argsG
    installedF writes otherBlocks zeroRel safe

/-- The reached pair is an input to the existing Active-phase simulation. -/
theorem AliasedActivationRun.active_phase {m : PhaseScheduler.Model}
    {t s atFT atFS afterFT afterFS activeT activeS : Sparse.State}
    (run : AliasedActivationRun m t s atFT atFS afterFT afterFS activeT activeS)
    (argsG : m.resultRel m.argGT m.argGS) :
    PhaseScheduler.Phase m (.inl m.atGT, activeT) (.inl m.atGS, activeS) :=
  .active (.call argsG) run.active

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
