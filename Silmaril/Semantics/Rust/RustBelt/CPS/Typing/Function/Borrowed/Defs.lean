module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- The fresh call lifetime is externally included in every lent lifetime. -/
def callExternal (E : ExternalCtx) (κs : List Lft) (fresh : Lft) : ExternalCtx :=
  κs.map (fun κ => (fresh, κ)) ++ E

/-- The original application with its callable path and argument paths. -/
def callPaths (p : Expr) (ps : List Expr) (k : Value) : Expr :=
  .app p ((endCallCont k).toExpr :: ps)

/-- Hasty argument entries in the order of the function's parameter vector. -/
noncomputable def callPathInputs {n : Nat} (sig : FunctionParams GF n) (ps : List Expr) :
    TypeCtx GF :=
  ps.zipWith (fun p ty => .hasty p (packedBox ty)) sig.args.toList

/-- The return receives the same pool, caller-context fraction, and token
on the intersection of the borrowed lifetime list. -/
noncomputable def borrowedCallResult (tid : NaInvPoolName) (L : LocalCtx) (qL : Qp)
    (κs : List Lft) (q : Qp) (ty : PackedType GF) (k : Value) : IProp GF :=
  iprop(∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtxAt qL L -∗
    lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗ packedBox ty tid [r] -∗
    WP (Expr.app k.toExpr [r.toExpr]) {{ _v, True }})

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
