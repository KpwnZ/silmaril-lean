module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen `fn_params` (`function.v:11–16`). The external field carries
the function's already elaborated lifetime constraints. -/
structure FunctionParams (GF : BundledGFunctors) [TypeG GF] (n : Nat) where
  external : Lft → ExternalCtx
  args : Vector (PackedType GF) n
  result : PackedType GF

noncomputable def packedBox (ty : PackedType GF) : Ownership GF := boxOwnership ty.size ty.own

noncomputable def functionInputs {n : Nat} (sig : FunctionParams GF n)
    (args : Vector Value n) : TypeCtx GF :=
  args.toList.zipWith (fun v ty => .hasty v.toExpr (packedBox ty)) sig.args.toList

def functionBody {n : Nat} (self ret : Binder) (params : Vector Binder n)
    (body : Expr) (closed : body.Closed (Binder.names (self :: ret :: params.toList)))
    (k : Value) (args : Vector Value n) : Expr :=
  let fn := Value.recursive self (ret :: params.toList) body closed
  (body.substValues (self :: ret :: params.toList) (fn :: k :: args.toList)).getD body

/-- The ownership field of frozen `fn` (`function.v:23–31`). The arity is
carried by the binder vector. The body remains boxed and guarded by a later. -/
noncomputable def functionOwnership {A : Type} {n : Nat}
    (fp : A → FunctionParams GF n) : Ownership GF :=
  fun _ vs => iprop(∃ (self ret : Binder) (params : Vector Binder n) (body : Expr)
      (closed : body.Closed (Binder.names (self :: ret :: params.toList))),
    ⌜vs = [Value.recursive self (ret :: params.toList) body closed]⌝ ∗
      ▷ ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n), □
        typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
          (functionInputs (fp x) args) (functionBody self ret params body closed k args))

/-- The continuation installed by frozen `call:` (`notation.v:90–91`). -/
def endCallBody (k : Value) : Expr :=
  .letIn .anon endLifetimeExpr (.app k.toExpr [.var "_r"])

def endCallCont (k : Value) : Value :=
  .recursive .anon [.named "_r"] (endCallBody k) (by
    have closed := closed_weaken _ k.closed (larger := ["_r"]) (by simp)
    simpa [endCallBody, endLifetimeExpr, Expr.letIn, Expr.Closed, Expr.isClosed,
      Expr.areClosed, Binder.names, Binder.name?, List.filterMap] using closed)

def callValues {n : Nat} (f : Value) (args : Vector Value n) (k : Value) : Expr :=
  .app f.toExpr ((endCallCont k :: args.toList).map Value.toExpr)

/-- The result continuation for the empty-lifetime-list call. It receives
  the original static fraction and pool, plus the boxed result. -/
noncomputable def callResult (ty : PackedType GF) (q : Qp) (k : Value) : IProp GF :=
  iprop(∀ (tid : NaInvPoolName) (r : Value), NonAtomicInvariant.own tid ⊤ -∗
    lft_tok (TypeG.atomicName GF) q static -∗ packedBox ty tid [r] -∗
    WP (Expr.app k.toExpr [r.toExpr]) {{ _v, True }})

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
