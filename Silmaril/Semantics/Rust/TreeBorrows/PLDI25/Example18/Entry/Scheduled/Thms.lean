module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.InitCall

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

/-- For every no-fork primitive step at a checked entry input, the complete
fragment has the same successor expression and physical state. -/
theorem primitive_unique {program : OpenCall.Program} {e a b : Source.Expr} {s t u : Sparse.State}
    (first : Source.PrimStep (Allocation.Head program) e s a t [])
    (second : Source.PrimStep (Head program) e s b u []) : (a, t) = (b, u) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.primitive_unique first second

/-- Every combined step is an Activation step or focuses on one of the
three entry events. In the latter case Activation has no step at that input. -/
theorem step_coverage {program : OpenCall.Program} {e : Source.Expr} {s next : Sparse.State}
    {thread : Thread} (step : Step program s e thread next) :
    Activation.Step program s e thread next ∨
      ((∃ frames redex, e = Source.fill frames redex ∧ EntryEvent redex) ∧
        ¬ Concurrent.Reducible (Activation.Step program) s e) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.step_coverage step

/-- Enabled no-fork heads have the same focus even when the tables differ. -/
theorem focus_unique {program other : OpenCall.Program} {s : Sparse.State}
    {k l : List Source.Frame} {a b a' b' : Source.Expr} {s₁ s₂ : Sparse.State}
    (first : Head program a s a' s₁ []) (second : Head other b s b' s₂ [])
    (eq : Source.fill k a = Source.fill l b) : k = l ∧ a = b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.focus_unique first second eq

/-- A checked no-fork primitive step excludes a fork at the evaluation focus. -/
theorem no_fork_focus {program : OpenCall.Program} {s next : Sparse.State} {e child : Source.Expr}
    {thread : Thread} {frames : List Source.Frame}
    (step : Step program s e thread next) : e ≠ Source.fill frames (.fork child) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.no_fork_focus step

/-- At a state and expression enabled in the post-entry semantics, adding
the three entry events introduces no additional successors. -/
theorem activation_step_iff {program : OpenCall.Program} {e : Source.Expr} {s next : Sparse.State}
    {thread : Thread} (ready : Concurrent.Reducible (Activation.Step program) s e) :
    Step program s e thread next ↔ Activation.Step program s e thread next :=
  ⟨Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.activation_of_step ready,
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.of_activation⟩

/-- An explicit child `InitCall` under any evaluation context is outside
the current post-entry caller. It still executes in the combined runtime. -/
theorem init_call_focus {program : OpenCall.Program} (s : Sparse.State) (frames : List Source.Frame) :
    Step program s (Source.fill frames .initCall)
      (asThread (Source.fill frames (.val [.callId s.nextCall]))) (Entry.initCall s) ∧
    ¬ Concurrent.Reducible (Activation.Step program) s (Source.fill frames .initCall) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.init_call_focus s frames

/-- The twelve forced entry steps of the actual singleton pools reach the
Reserved phase derived from allocation and retag. Under the source safety
premise at that phase, the ranked adequacy result lifts to the full entry
runtime, for every reachable target step and schedule. -/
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
        (PhaseScheduler.runtimePool (PhaseScheduler.entryS m atFS)) → Refinement m target source) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.InitCall.init_call_adequacy
    related wfT wfS rootT rootS publicByte bounds tables argsF argsG writes otherBlocks zeroRel

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
