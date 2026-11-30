module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

instance unblock_tctx_nil (κ : Lft) : UnblockTctx (GF := GF) κ [] [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.unblock_tctx_nil κ

/-- Use the head entry's death wand, then return it at the same path. -/
instance unblock_tctx_cons_unblock (κ : Lft) (p : Expr) (own : Ownership GF) {T U : TypeCtx GF}
    [tail : UnblockTctx κ T U] : UnblockTctx κ (.blocked p κ own :: T) (.hasty p own :: U) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.unblock_tctx_cons_unblock κ p own tail

/-- Retain a framed head while unblocking the tail. The source uses this as a fallback. -/
instance (priority := 100) unblock_tctx_cons (κ : Lft) (x : TypeCtxEntry GF) {T U : TypeCtx GF}
    [tail : UnblockTctx κ T U] : UnblockTctx κ (x :: T) (x :: U) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.unblock_tctx_cons κ x tail

/-- The exact-lifetime policy derived from the three frozen instances. -/
theorem unblock_tctx_entries (κ : Lft) (T : TypeCtx GF) : UnblockTctx κ T (unblockEntries κ T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.unblock_tctx_entries κ T

/-- The actual end-lifetime marker pays one step at the empty mask. -/
theorem wp_end_lifetime (post : Value → IProp GF) :
    (▷ post (.lit .poison)) ⊢ WP endLifetimeExpr @ (∅ : CoPset) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_end_lifetime post

/-- Frozen [`programs.v:type_endlft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L164-175).
Consume the head local lifetime's full fresh token and ending wand across
the marker's step. The tail lifetime context, pool and continuation context
pass to the body after the full-mask context update. -/
theorem type_endlft (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T U : TypeCtx GF)
    (κ : Lft) (parents : List Lft) (e : Expr) (closed : e.Closed []) (unblock : UnblockTctx κ T U) :
    typedBody E L C U e ⊢ typedBody E ((κ, parents) :: L) C T (.letIn .anon endLifetimeExpr e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_endlft E L C T U κ parents e closed unblock

/-- End the lifetime and recover every entry explicitly blocked at it. -/
theorem type_endlft_unblock_entries (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (κ : Lft) (parents : List Lft) (e : Expr) (closed : e.Closed []) :
    typedBody E L C (unblockEntries κ T) e ⊢
      typedBody E ((κ, parents) :: L) C T (.letIn .anon endLifetimeExpr e) :=
  type_endlft E L C T _ κ parents e closed (unblock_tctx_entries κ T)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
