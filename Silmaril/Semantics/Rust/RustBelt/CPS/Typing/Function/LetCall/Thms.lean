module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_letcall`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L364-397).
The new continuation follows from the substituted body, with the
boxed result prepended to the residual context and the same local lifetimes. -/
theorem type_letcall {A : Type} (x : A) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (fp : A → FunctionParams GF ps.length)
    (b : Binder) (e : Expr) (closed : e.Closed (Binder.names [b])) (closedP : p.Closed [])
    (closedPs : ∀ path ∈ ps, path.Closed [])
    (memFn : .hasty p (functionOwnership fp) ∈ T)
    (alive : ∀ κ ∈ L.map Prod.fst, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) κ) L ((fp x).external κ))
    (extract : TypeCtxExtractCtx E L (callPathInputs (fp x) ps) T rest) :
    (∀ r : Value, typedBody E L C (.hasty r.toExpr (packedBox (fp x).result) :: rest)
      (Expr.substBinder b r.toExpr e)) ⊢ typedBody E L C T (letCall p ps b e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_letcall
    x E L C T rest p ps fp b e closed closedP closedPs memFn alive env extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
