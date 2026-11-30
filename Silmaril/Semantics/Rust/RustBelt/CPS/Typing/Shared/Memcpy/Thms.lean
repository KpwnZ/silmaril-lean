module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The shared-source part of frozen
[`type_memcpy_iris`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-267)
with full destination points-to supplied directly. Evaluate the source hasty
path, execute the recursive source closure, and close the entire read loan.
The destination receives the copied vector and its ownership. -/
theorem wp_memcpy_from_shared (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (tid : NaInvPoolName) (qL : Qp) (F : CoPset) (mask : ↑lftN ∪ ↑lrustN ⊆ F)
    (p : Expr) (dst : Location) (old : List Value) (lengthEq : old.length = layout.size) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗ localCtxAt qL L -∗
      typeCtxEntry tid (.hasty p (shrCopyOwnership κ layout.own)) -∗ mapstoVec dst 1 old -∗
        WP (memcpyExpr (.lit (.loc dst)) (.lit (.int layout.size)) p) @ F {{ w,
          ⌜w = .lit .poison⌝ ∗ ownedCells dst layout.own tid ∗
            NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗
            typeCtxEntry tid (.hasty p (shrCopyOwnership κ layout.own)) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_memcpy_from_shared E L κ layout alive tid qL F mask
    p dst old lengthEq

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
