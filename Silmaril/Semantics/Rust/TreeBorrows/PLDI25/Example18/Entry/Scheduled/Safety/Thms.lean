module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

open PhaseScheduler (Model Slot runtimePool entryS RelatedPrograms)
open Concurrent (PoolSafe PoolSteps)

/-- The admitted caller grammar contains the current evaluation focus. -/
theorem continuation_focus {m : Model} {a : Source.Expr} (k : List Source.Frame)
    (running : a.toResult = none) (input : SourceContinuation m (Source.fill k a)) :
    SourceContinuation m a :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.continuation_focus k running input

/-- Under the admitted source syntax, each combined step is an Activation
step and its running successor remains in the same syntax. -/
theorem continuation_step {m : Model} {e : Source.Expr} {s next : Sparse.State} {thread : Thread}
    (programs : RelatedPrograms m) (input : SourceContinuation m e)
    (step : Step m.sourceProgram s e thread next) :
    Activation.Step m.sourceProgram s e thread next ∧
      ∀ e', thread = .inl e' → SourceContinuation m e' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.continuation_step programs input step

/-- From the literal call to f, both runtimes have the same finite schedules and endpoints. -/
theorem reserved_steps_iff {m : Model} {s : Sparse.State} (programs : RelatedPrograms m)
    {schedule : List Nat} {last : Pool} :
    PoolSteps (Step m.sourceProgram) (runtimePool (entryS m s)) schedule last ↔
      PoolSteps (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) schedule last :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.reserved_steps_iff programs

/-- Use the checked entry schedule to transport source safety to the Reserved continuation. -/
theorem source_handoff_safe {m : Model} {s : Sparse.State} {first : Slot} {n : Nat}
    (programs : RelatedPrograms m) (entryRun : Prefix m.sourceProgram n first (entryS m s))
    (safe : PoolSafe (Step m.sourceProgram) (runtimePool first)) :
    PoolSafe (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.source_handoff_safe programs entryRun safe

/-- A source return from the literal initial pool is equivalent to a return
with the same result and state after the forced prefix and an Activation
schedule. Both directions use the checked prefix and related programs. -/
theorem source_return_iff {m : Model} {s : Sparse.State} {first : Slot} {n : Nat}
    (programs : RelatedPrograms m) (entryRun : Prefix m.sourceProgram n first (entryS m s))
    {schedule : List Nat} {last : Pool} {value : Source.Result} :
    (PoolSteps (Step m.sourceProgram) (runtimePool first) schedule last ∧
      last.threads[0]? = some (.inr value)) ↔
    ∃ tail, schedule = List.replicate n 0 ++ tail ∧
      PoolSteps (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) tail last ∧
      last.threads[0]? = some (.inr value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.source_return_iff programs entryRun

/-- Source safety at the literal InitCall pool suffices for the singleton
observation theorem on the combined runtime. The twelve checked reductions
derive the Reserved state, and the admitted callee grammar supplies the
inverse progress direction needed at its reachable source slots. -/
theorem init_call_refines {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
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
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : Concurrent.PoolSafe (Step programS)
      (PhaseScheduler.runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix programT 12 target (PhaseScheduler.entryT m atFT) ∧
      Prefix programS 12 source (PhaseScheduler.entryS m atFS) ∧
      Reserved m atFT atFS ∧
      Concurrent.PoolSafe (Activation.Step programS) (PhaseScheduler.runtimePool (PhaseScheduler.entryS m atFS)) ∧
      Refinement m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.init_call_refines
    related wfT wfS rootT rootS publicByte bounds tables argsF argsG writes otherBlocks zeroRel safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
