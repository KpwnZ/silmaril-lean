module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRefVariance

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef

open Iris Lifetime Packed
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`uniq_mono`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L48-67)
and its [contextual form](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L104-107).
Shorten the reference lifetime with invariant pointee typing. Ownership
transports the registered borrow through a guarded equivalence. Sharing
keeps the fractured pointer cell and uses inclusion of the intersections. -/
theorem uniq_mono (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (source target : PackedType GF)
    (incl : LocalLifetimeIncl (GF := GF) E L κ₂ κ₁) (same : eqtype E L source target) :
    subtype E L (packedUniqueRef κ₁ source) (packedUniqueRef κ₂ target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.uniq_mono E L κ₁ κ₂ source target incl same

/-- Frozen [`uniq_proper`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L71-73).
Both lifetime inclusions and full pointee equivalence induce equivalence
of the packed unique references. -/
theorem uniq_proper (E : ExternalCtx) (L : LocalCtx) (κ₁ κ₂ : Lft) (source target : PackedType GF)
    (sameLft : LocalLifetimeIncl (GF := GF) E L κ₁ κ₂ ∧ LocalLifetimeIncl (GF := GF) E L κ₂ κ₁)
    (sameTy : eqtype E L source target) : eqtype E L (packedUniqueRef κ₁ source) (packedUniqueRef κ₂ target) :=
  ⟨uniq_mono E L κ₁ κ₂ source target sameLft.2 sameTy,
    uniq_mono E L κ₂ κ₁ target source sameLft.1 ⟨sameTy.2, sameTy.1⟩⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef
