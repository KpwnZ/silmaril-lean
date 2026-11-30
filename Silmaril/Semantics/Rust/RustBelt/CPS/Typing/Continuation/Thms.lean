module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Continuation

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_cont`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L28-43).
The enclosing body and the boxed recursive body both get the new
continuation. Its calls check the declared lifetime and argument contexts. -/
theorem type_cont {n : Nat} (E : ExternalCtx) (entryL bodyL : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (inputs : Vector Value n → TypeCtx GF) (name : Binder)
    (params : Vector Binder n) (cont body : Expr)
    (closedCont : cont.Closed (Binder.names (name :: params.toList)))
    (closedBody : body.Closed (Binder.names [name])) :
    (∀ k : Value, typedBody E bodyL (⟨k, entryL, n, inputs⟩ :: C) T
      (Expr.substBinder name k.toExpr body)) ⊢
    (□ ∀ (k : Value) (args : Vector Value n), typedBody E entryL
      (⟨k, entryL, n, inputs⟩ :: C) (inputs args) (continuationBody name params cont k args)) -∗
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_cont E entryL bodyL C T inputs name params
    cont body closedCont closedBody

/-- Frozen [`type_cont_norec`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L45-59).
The bound continuation takes its body from the unboxed premise and runs
under the original continuation context after its call's beta step. -/
theorem type_cont_norec {n : Nat} (E : ExternalCtx) (entryL bodyL : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (inputs : Vector Value n → TypeCtx GF) (name : Binder)
    (params : Vector Binder n) (cont body : Expr)
    (closedCont : cont.Closed (Binder.names (name :: params.toList)))
    (closedBody : body.Closed (Binder.names [name])) :
    (∀ k : Value, typedBody E bodyL (⟨k, entryL, n, inputs⟩ :: C) T
      (Expr.substBinder name k.toExpr body)) ⊢
    (∀ (k : Value) (args : Vector Value n), typedBody E entryL C
      (inputs args) (continuationBody name params cont k args)) -∗
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_cont_norec E entryL bodyL C T inputs name params
    cont body closedCont closedBody

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
