module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient

open Iris Iris.BI Packed Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Both variants of the concrete three-cell aggregate satisfy packed Copy. -/
theorem aggregate_copy : PackedCopy (aggregate (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient.aggregate_copy

/-- Allocate a three-cell destination, copy the tagged aggregate from its
shared source, then free the destination. The continuation receives the
original shared reference and frame with the original local context. -/
theorem alloc_copy_free (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (src : Location) (k : Value)
    (frame : TypeCtxEntry GF) :
    let source := TypeCtxEntry.hasty (.lit (.loc src)) (sharedRef κ aggregate).own
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [source, frame]⟩
    (⊢ typedBody E L [ret] [frame, source] (allocCopyFree (.lit (.loc src)) k.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient.alloc_copy_free E L κ alive src k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateCopyClient
