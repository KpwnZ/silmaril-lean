module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRefReborrow

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Iris Lifetime Packed
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`tctx_extract_hasty_reborrow`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L123-130).
Reborrow the source at the shorter lifetime, then convert only the new
entry using invariant pointee equivalence. Its death wand returns the
parent at the original path and type. -/
theorem tctx_extract_hasty_reborrow (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (target source : PackedType GF) (κ κ' : Lft) (T : TypeCtx GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ' κ) (same : eqtype E L target source) :
    TypeCtxExtractHasty E L p (packedUniqueRef κ' target).own
      (.hasty p (packedUniqueRef κ source).own :: T)
      (.blocked p κ' (packedUniqueRef κ source).own :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.tctx_extract_hasty_reborrow
    E L p target source κ κ' T incl same

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
