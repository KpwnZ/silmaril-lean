module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open OpenCall (Program ResultRel ScalarRel PreservesCaller seq callExpr)

/-- Source reducibility at the filled call supplies source table lookup.
The matching installed target and admitted bodies give target progress. -/
theorem framed_callee_progress {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT restS : Source.Expr} {t s : Sparse.State}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (pending : Pending allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (sourceReady : Concurrent.Reducible (Activation.Step programS) s (seq eS restS)) :
    Concurrent.Reducible (Activation.Step programT) t (seq eT restT) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.framed_callee_progress tables pending world sourceReady

/-- Match every target step under the caller's let. The successor retains
the shared frame and write permissions. It is either another related
callee pair or the exact pair of resumed continuations with related
results. An empty source match strictly decreases the syntax rank. -/
theorem framed_callee_step {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {eT eS restT restS : Source.Expr} {t s t' : Sparse.State} {next : Thread}
    (tables : ProgramRel programT programS allowed scalarRel resultRel)
    (pending : Pending allowed scalarRel resultRel eT eS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s)
    (sourceReady : Concurrent.Reducible (Activation.Step programS) s (seq eS restS))
    (targetStep : Activation.Step programT t (seq eT restT) next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step programS) n (.inl (seq eS restS)) s peer s' ∧
      World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' ∧
      CallNext allowed scalarRel resultRel restT restS next peer ∧
      (n = 0 → rank next < rank (.inl (seq eT restT))) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.framed_callee_step
    tables pending world sourceReady targetStep

/-- For a selected slot, derive finite call and continuation runs from
the related program tables, the actual source lookup and the syntax
relation's decreasing body measure. -/
theorem complete_call {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    {t s : Sparse.State} {name : String} {argT argS : Source.Result} {restT restS : Source.Expr}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) (args : resultRel argT argS)
    (installed : ∃ fnS, programS name = some fnS)
    (world : World allowed scalarRel view owners call tag cell loc phase t s) :
    ∃ t' s' rt rs,
      OpenCall.ContinuationRun (Activation.Step programT) (Activation.Step programS)
        (.inl (seq (callExpr name argT) restT)) (.inl (seq (callExpr name argS) restS))
        (asThread restT) (asThread restS) t s t' s' ∧
      resultRel rt rs ∧ World allowed scalarRel view owners call tag cell loc phase t' s' ∧
      PreservesCaller view owners loc t s t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.complete_call tables args installed world

/-- The ranked fixed-pool simulation for admitted callees and admitted
continuations under one shared private frame. -/
@[expose] def simulation {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) :
    Concurrent.LocalSimulation (Activation.Step programT) (Activation.Step programS) resultRel where
  stateRel t s _ := World allowed scalarRel view owners call tag cell loc phase t s
  threadRel _ := ThreadRel allowed scalarRel resultRel
  rank _ target _ := rank target
  progress := by
    intro _ source i _ _ world lookup safe related
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.thread_progress tables related world rfl (fun eq => safe .refl (eq ▸ lookup))
  matchStep := by
    intro _ _ source i _ _ _ world lookup safe related step
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.thread_match tables related world rfl (fun eq => safe .refl (eq ▸ lookup)) step
  finish := by
    intro _ source _ _ _ _ _ _ related
    obtain ⟨n, v', run, values, _⟩ :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.finished_thread (s := source.state) related rfl
    exact ⟨n, v', source.state, run, values⟩

/-- When the target slot has returned, the source can discard its pending
administrative results and finish without changing the shared state. -/
theorem framed_finish {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {tag : Tag} {cell loc : Location} {phase : Permission}
    (tables : ProgramRel programT programS allowed scalarRel resultRel) :
    (simulation (view := view) (owners := owners) (call := call) (tag := tag)
      (cell := cell) (loc := loc) (phase := phase) tables).FramedFinish := by
  intro _ source _ _ _ related _ targetAt lookup
  obtain ⟨n, v', run, _, final⟩ := Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.finished_thread (s := source.state)
    (related.2.2 _ _ _ targetAt lookup) rfl
  exact ⟨n, v', source.state, run, related.1, final⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
