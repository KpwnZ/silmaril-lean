module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointerRead
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_deref_shr_own_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L116-132).
Read the outer pointer cell and initialize the inner sharing in the masked
step. Close the outer loan and rejoin the two exact lifetime fractions. -/
theorem type_deref_shr_own_instr (n : Nat) (ty : PackedType GF) (E : ExternalCtx) (L : LocalCtx)
    (κ : Lft) (p : Expr) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedInstruction E L [.hasty p (sharedRef κ (packedOwnPtr n ty)).own]
      (.read .na1 p) (fun v => [.hasty v.toExpr (sharedRef κ ty).own]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.type_deref_shr_own_instr ty E L κ p alive

/-- Frozen [`type_deref_shr_own`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L134-140).
Extract the outer reference from the supplied context and pass the shared
inner reference and the residual context to the body. -/
theorem type_deref_shr_own (n : Nat) (ty : PackedType GF) (E : ExternalCtx) (L : LocalCtx)
    (C : ContCtx GF) (T rest : TypeCtx GF) (κ : Lft) (p : Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (sharedRef κ (packedOwnPtr n ty)).own T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr (sharedRef κ ty).own :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Typing.type_let E L C T rest [.hasty p (sharedRef κ (packedOwnPtr n ty)).own]
    (fun v => [.hasty v.toExpr (sharedRef κ ty).own]) x (.read .na1 p) e closed
    (type_deref_shr_own_instr n ty E L κ p alive) extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
