module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

/-- Entry adds InitCall, singleton allocation and function-entry retag to
the existing no-fork fragment. Copy, let and write use their existing rules. -/
@[expose] def Head (program : OpenCall.Program) : Source.HeadRelation :=
  fun e s e' s' spawned =>
    Allocation.Head program e s e' s' spawned ∨
    SuffixHead e s e' s' spawned ∨ LoadHead e s e' s' spawned

@[expose] def Step (program : OpenCall.Program) : OpenCall.LeafStep :=
  fun s e next s' => ∃ e', Source.PrimStep (Head program) e s e' s' [] ∧ next = asThread e'

/-- The exact head input shapes added to the post-entry model. -/
inductive EntryEvent : Source.Expr → Prop where
  | initCall : EntryEvent .initCall
  | alloc : EntryEvent (.alloc 1)
  | retag (loc : Location) (old : Sparse.NumericTag) (call : CallId) :
      EntryEvent (.retag (.val [.pointer loc old]) (.val [.callId call]) .mutable false 1 .fnEntry)

/-- Each actual target transition agrees with the certified next expression
and state. The index counts the reductions before the Reserved call to f. -/
inductive Prefix (program : OpenCall.Program) : Nat → PhaseScheduler.Slot → PhaseScheduler.Slot → Prop where
  | done {last} : Prefix program 0 last last
  | advance {n e s next last} :
      Step program s e next.1 next.2 →
      (∀ {thread state}, Step program s e thread state → (thread, state) = next) →
      Prefix program n next last → Prefix program (n + 1) (.inl e, s) last

@[expose] def initial (s : Sparse.State) (loc : Location) (old : Sparse.NumericTag)
    (argF argG : Source.Result) (side : Bool) : PhaseScheduler.Slot :=
  (.inl (Allocation.entryExpr (.pointer loc old) argF argG side), s)

/-- The physical state and static tables when the checked entry hands the
only slot to the existing phase scheduler. -/
structure Reserved (m : PhaseScheduler.Model) (t s : Sparse.State) : Prop where
  programs : PhaseScheduler.RelatedPrograms m
  world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
    m.loc (.reserved false) t s
  site : Activation.Site m.cell m.loc m.root m.via m.call t s

/-- Observations of the extended no-fork runtime at the two initial pools. -/
structure Refinement (m : PhaseScheduler.Model) (target source : PhaseScheduler.Slot) : Prop where
  fairDivergence :
    Concurrent.FairDiverges (Step m.targetProgram) (PhaseScheduler.runtimePool target) →
      Concurrent.FairDiverges (Step m.sourceProgram) (PhaseScheduler.runtimePool source)
  returns : ∀ {schedule : List Nat} {last : Pool} {value : Source.Result},
    Concurrent.PoolSteps (Step m.targetProgram) (PhaseScheduler.runtimePool target) schedule last →
    last.threads[0]? = some (.inr value) →
    ∃ schedule' sourceLast,
      Concurrent.PoolSteps (Step m.sourceProgram) (PhaseScheduler.runtimePool source) schedule' sourceLast ∧
      sourceLast.threads[0]? = some (.inr (.val [])) ∧
      PhaseScheduler.Observe m (value, last.state) (.val [], sourceLast.state)
  targetSafe : Concurrent.PoolSafe (Step m.targetProgram) (PhaseScheduler.runtimePool target)
  sourceSafe : Concurrent.PoolSafe (Step m.sourceProgram) (PhaseScheduler.runtimePool source)

@[expose] def model (programT programS : OpenCall.Program) (allowed : Sparse.Place → Prop)
    (scalarRel : OpenCall.ScalarRel) (resultRel : OpenCall.ResultRel) (view : HeapletView)
    (owners : CallMap) (source : Sparse.State) (loc : Location) (old : Sparse.NumericTag)
    (block : Block) (argFT argFS argGT argGS : Source.Result) : PhaseScheduler.Model :=
  let call := source.nextCall
  let p := Allocation.cell source block
  let via := source.nextTag + 1
  ⟨programT, programS, allowed, scalarRel, resultRel, Allocation.localView view p.location,
    ownCall (ownCall owners call []) call [([old, via], loc)], call, old, via, p, loc,
    argFT, argFS, argGT, argGS⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
