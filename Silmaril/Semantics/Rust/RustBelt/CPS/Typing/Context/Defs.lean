module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_context.v:165–168`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L165-168).
An inclusion transforms the type context at the full mask and returns the
local context at the original fraction. -/
def TypeCtxIncl (E : ExternalCtx) (L : LocalCtx) (T U : TypeCtx GF) : Prop :=
  ∀ (tid : NaInvPoolName) (q : Qp),
    ⊢ lftCtx -∗ externalCtx E -∗ localCtxAt q L -∗
      typeCtx tid T ={⊤}=∗ localCtxAt q L ∗ typeCtx tid U

/-- The source `tctx_extract_hasty` puts one hasty entry before the residual context. -/
def TypeCtxExtractHasty (E : ExternalCtx) (L : LocalCtx) (p : Expr) (own : Ownership GF)
    (T rest : TypeCtx GF) : Prop :=
  TypeCtxIncl E L T (.hasty p own :: rest)

/-- The source `tctx_extract_ctx` puts the extracted context before the residual context. -/
def TypeCtxExtractCtx (E : ExternalCtx) (L : LocalCtx) (input T rest : TypeCtx GF) : Prop :=
  TypeCtxIncl E L T (input ++ rest)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
