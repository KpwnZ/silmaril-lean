module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

open OpenCall (Program ScalarRel FramedState ContinuationRun seq)

/-- The combined no-fork leaf includes the open-call fragment. -/
theorem includes_call (program : Program) : OpenCall.Includes (Step program) program :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.includes_call program

/-- Embed the existing post-`g` load and suffix steps in the combined leaf. -/
theorem after_g_to_step {program : Program} {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (run : AfterGStep s e next s') : Step program s e next s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.after_g_to_step run

/-- Each side performs the literal local copy, dereference, write and let.
The Reserved caller and allocation shape derive the Active caller frame,
including the unchanged initialized protector footprint. The derived
ownership and cleanup facts are the premises of the post-`g` suffix. -/
theorem activate_after_f {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Site cell loc root via call t s) :
    Concurrent.LocalSteps (Step programT) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (Step programS) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.activate_after_f argGT argGS framed site

/-- Discharge the activation premise of `OpenCall.resume_f_then_g` using the
four literal steps per side. The two admitted call runs remain premises.
The conclusion carries the state evidence needed at the suffix boundary. -/
theorem resume_f_then_g {programT programS : Program} {scalarRel : ScalarRel}
    {resultRel : OpenCall.ResultRel} {view : HeapletView} {owners : CallMap}
    {call : CallId} {root via : Sparse.NumericTag} {cell : Sparse.Place} {loc : Location}
    {t s fT fS finalT finalS : Sparse.State}
    {argFT argFS argGT argGS retFT retFS retGT retGS : Source.Result}
    {fnFT fnFS fnGT fnGS : OpenCall.Function}
    (lookupFT : programT "f" = some fnFT) (lookupFS : programS "f" = some fnFS)
    (lookupGT : programT "g" = some fnGT) (lookupGS : programS "g" = some fnGS)
    (fBody : OpenCall.PublicRun programT programS scalarRel resultRel view owners loc
      (fnFT.apply argFT) t (fnFS.apply argFS) s retFT fT retFS fS)
    (gBody : OpenCall.PublicRun programT programS scalarRel resultRel (activeView view [root, via] loc) owners loc
      (fnGT.apply argGT) (activatedState fT loc via 0) (fnGS.apply argGS) (activatedState fS loc via 10)
      retGT finalT retGS finalS)
    (initial : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (site : Site cell loc root via call t s) :
    ContinuationRun (Step programT) (Step programS)
      (.inl (seq (OpenCall.callExpr "f" argFT) (OpenCall.afterF cell call argGT true)))
      (.inl (seq (OpenCall.callExpr "f" argFS) (OpenCall.afterF cell call argGS false)))
      (asThread (OpenCall.afterG cell call true)) (asThread (OpenCall.afterG cell call false)) t s finalT finalS ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      finalT finalS ∧
    ActivatedRetag finalS call [root, via] loc ∧
    ProtectedScalar (activeView view [root, via] loc) owners finalS call [root, via] loc ∧
    LocalCleanup finalT finalS loc cell.location cell.tag ∧ finalT.heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.resume_f_then_g
    lookupFT lookupFS lookupGT lookupGS fBody gBody initial site

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
