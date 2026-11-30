module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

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
