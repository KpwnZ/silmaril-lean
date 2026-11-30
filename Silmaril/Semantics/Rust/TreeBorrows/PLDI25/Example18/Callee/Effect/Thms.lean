module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee

open OpenCall (Program ResultRel ScalarRel PreservesCaller seq callExpr)

/-- The original ranked callee match with its exact permitted heap effect. -/
theorem framed_callee_step_effect {programT programS : Program} {allowed : Sparse.Place → Prop}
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
      (n = 0 → rank next < rank (.inl (seq eT restT))) ∧ Effect allowed t s t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.framed_callee_step_effect
    tables pending world sourceReady targetStep

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee
