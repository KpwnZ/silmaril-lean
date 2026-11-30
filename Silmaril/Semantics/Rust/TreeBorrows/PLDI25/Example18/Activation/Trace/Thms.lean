module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

open OpenCall (Program ScalarRel FramedState ContinuationRun seq)

/-- Embed a step from the access-indexed activation trace. -/
theorem trace_step {program : Program} {cell : Sparse.Place} {loc : Location}
    {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : TraceStep program cell loc s e next s') : Step program s e next s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.trace_step step

/-- Embed the checked activation trace in the original operational leaf. -/
theorem trace_steps {program : Program} {cell : Sparse.Place} {loc : Location}
    {n : Nat} {s s' : Sparse.State} {first last : Thread}
    (run : Concurrent.LocalSteps (TraceStep program cell loc) n first s last s') :
    Concurrent.LocalSteps (Step program) n first s last s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.trace_steps run

/-- Retain the actual copy and write sites in the four checked activation steps. -/
theorem activate_after_f_trace {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Site cell loc root via call t s) :
    Concurrent.LocalSteps (TraceStep programT cell loc) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (TraceStep programS cell loc) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.activate_after_f_trace argGT argGS framed site

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
