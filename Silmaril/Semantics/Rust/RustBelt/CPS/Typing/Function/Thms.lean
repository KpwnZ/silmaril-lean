module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors}
local bi (IProp GF)

/-- The actual CPS beta step with any number of already evaluated arguments. -/
theorem wp_rec_values [LRustG GF] (self : Binder) (params : List Binder) (body : Expr)
    (closed : body.Closed (Binder.names (self :: params))) (args : List Value) {result : Expr}
    (subst : body.substValues (self :: params) (.recursive self params body closed :: args) = some result)
    (post : Value → IProp GF) :
    (▷ WP result {{ post }}) ⊢
      WP (Expr.app (Value.recursive self params body closed).toExpr (args.map Value.toExpr)) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_rec_values self params body closed args subst post

/-- The evaluated arguments instantiate the genuine CPS function body. -/
theorem functionBody_substitution {n : Nat} (self ret : Binder) (params : Vector Binder n)
    (body : Expr) (closed : body.Closed (Binder.names (self :: ret :: params.toList)))
    (k : Value) (args : Vector Value n) :
    body.substValues (self :: ret :: params.toList)
      (.recursive self (ret :: params.toList) body closed :: k :: args.toList) =
        some (functionBody self ret params body closed k args) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.functionBody_substitution self ret params body closed k args

variable [G : TypeG GF]

/-- Introduce the guarded function ownership from checked bodies, at every thread index. -/
theorem function_value_own {A : Type} {n : Nat} (fp : A → FunctionParams GF n)
    (self ret : Binder) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (self :: ret :: params.toList)))
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (functionInputs (fp x) args) (functionBody self ret params body closed k args))
    (tid : NaInvPoolName) :
    ⊢ functionOwnership fp tid [.recursive self (ret :: params.toList) body closed] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.function_value_own fp self ret params body closed typed tid

/-- Frozen `type_call_iris` (`function.v:304–322`) for value arguments and
an empty borrowed-lifetime list. The fresh call lifetime ends before the
result continuation receives the original pool, static fraction, and box. -/
theorem type_call_iris_values {A : Type} {n : Nat} (E : ExternalCtx) (x : A)
    (fp : A → FunctionParams GF n) (args : Vector Value n) (q : Qp)
    (tid : NaInvPoolName) (f k : Value)
    (env : ∀ κ, Packed.ExternalCtxSat (GF := GF) E [] ((fp x).external κ)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗
      lft_tok G.atomicName q static -∗ functionOwnership fp tid [f] -∗
      typeCtx tid (functionInputs (fp x) args) -∗ callResult (fp x).result q k -∗
      WP (callValues f args k) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_call_iris_values E x fp args q tid f k env

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
