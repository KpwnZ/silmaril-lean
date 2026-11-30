module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The `FP_wf` signature of `fn(∅; fty) → retty` in frozen
`typing/lib/spawn.v:84–87`. -/
def spawnCallOnceParams (fty retty : PackedType GF) (fwf : TyWf fty) (rwf : TyWf retty) :
    FunctionParams GF 1 :=
  ⟨fun κ => fwf.wfE ++ ty_outlives_E fwf κ ++ rwf.wfE ++ ty_outlives_E rwf κ,
    Vector.singleton fty, retty⟩

/-- The external field of the frozen spawn signature, including the
declared outlives-static constraints and the entries inserted by `FP_wf`.
The returned `join_handle retty` inherits the metadata of `retty`. -/
def spawnFunctionExternal (fty retty : PackedType GF) (fwf : TyWf fty) (rwf : TyWf retty)
    (κ : Lft) : ExternalCtx :=
  ty_outlives_E fwf static ++ ty_outlives_E rwf static ++ (spawnCallOnceParams fty retty fwf rwf).external κ

/-- Frozen child's result continuation, `finish [c; r]` (`typing/lib/spawn.v:78–80`). -/
def spawnFinishBody (finish handle : Value) : Expr :=
  .app finish.toExpr [handle.toExpr, .var "r"]

def spawnFinishCont (finish handle : Value) : Value :=
  .recursive .anon [.named "r"] (spawnFinishBody finish handle) (by
    have f := closed_weaken _ finish.closed (larger := ["r"]) (by simp)
    have c := closed_weaken _ handle.closed (larger := ["r"]) (by simp)
    change (finish.toExpr.isClosed ["r"] && (handle.toExpr.isClosed ["r"] && true)) = true
    simp only [show finish.toExpr.isClosed ["r"] = true from f,
      show handle.toExpr.isClosed ["r"] = true from c, Bool.and_self])

/-- The remaining finish specification consumes the child pool and the
result boxed at the parent index. Its proof may own the finish handle. -/
noncomputable def spawnFinishResult (ty : Packed.PackedType GF) (parent : NaInvPoolName)
    (finish handle : Value) : IProp GF :=
  iprop(∀ (child : NaInvPoolName) (r : Value), NonAtomicInvariant.own child ⊤ -∗
    packedBox ty parent [r] -∗
    WP (Expr.app finish.toExpr [handle.toExpr, r.toExpr]) {{ _v, True }})

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
