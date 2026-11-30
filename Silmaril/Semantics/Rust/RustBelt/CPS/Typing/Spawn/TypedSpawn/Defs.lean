module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.FunctionType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]

/-- The worker's actual `call:`, with `Endlft` before its result continuation. -/
def spawnWorkerCall (worker arg k : Expr) : Expr :=
  .app worker [.recursive .anon [.named "_r"]
    (.letIn .anon endLifetimeExpr (.app k [.var "_r"])), arg]

/-- The child's `letcall` from frozen `spawn.v:78–80`. -/
def spawnWorkerBody (worker arg : Expr) : Expr :=
  .letCont (.named "_k") [.named "r"] (.app finishFn.toExpr [.var "c", .var "r"])
    (spawnWorkerCall worker arg (.var "_k"))

def spawnWorkerExpr (worker arg : Expr) : Expr :=
  .recursive .anon [.named "c"] (spawnWorkerBody worker arg)

/-- The child value after substituting the typed worker and its boxed environment. -/
def spawnWorker (f arg : Value) : Value :=
  .recursive .anon [.named "c"] (spawnWorkerBody f.toExpr arg.toExpr) (by
    have f := closed_weaken _ f.closed (larger := ["_k", "c"]) (by simp)
    have a := closed_weaken _ arg.closed (larger := ["_k", "c"]) (by simp)
    have fin := closed_weaken _ finishFn.closed (larger := ["_k", "r", "c"]) (by simp)
    simp [spawnWorkerBody, spawnWorkerCall, endLifetimeExpr, Expr.letCont, Expr.letIn,
      Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap, f, a, fin])

def spawnLibraryAfterLet (k arg : Expr) : Expr :=
  spawnBoxWith (some k) (spawnWorkerExpr (.var "call_once") arg)

/-- Frozen typed-library spawn wrapper, including the `call_once` let,
the allocating primitive, `letalloc` of the handle box, and `return:`. -/
def spawnLibraryBody (worker : Value) (k arg : Expr) : Expr :=
  .letIn (.named "call_once") worker.toExpr (spawnLibraryAfterLet k arg)

def spawnLibraryFn (worker : Value) : Value :=
  .recursive .anon [.named "return", .named "f"]
    (spawnLibraryBody worker (.var "return") (.var "f")) (by
    have h := closed_weaken _ worker.closed (larger := ["return", "f"]) (by simp)
    simpa [spawnLibraryBody, spawnLibraryAfterLet, spawnBoxWith, spawnWorkerExpr, spawnWorkerBody,
      spawnWorkerCall, spawnFn, spawnBody, spawnAfterAlloc, boxHandleTailWith, boxHandleOutput,
      finishFn, finishBody, newExpr, newFn, endLifetimeExpr, Expr.letCont, Expr.letIn,
      Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap,
      Value.toExpr] using h)

/-- Frozen `fn(E; fty) → join_handle retty`. The handle has the result
type's well-formedness metadata, already included in the external field. -/
noncomputable def spawnFunctionParams (fty retty : PackedType GF) (fwf : TyWf fty)
    (rwf : TyWf retty) : FunctionParams GF 1 :=
  ⟨spawnFunctionExternal fty retty fwf rwf, Vector.singleton fty, joinHandleType retty⟩

noncomputable def spawnFunctionType (fty retty : PackedType GF) (fwf : TyWf fty)
    (rwf : TyWf retty) : PackedType GF :=
  packedUnaryFunction (spawnFunctionParams fty retty fwf rwf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
