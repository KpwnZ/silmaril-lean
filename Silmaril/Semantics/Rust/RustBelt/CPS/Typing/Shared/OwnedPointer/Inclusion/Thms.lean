module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointerInclusion

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`own_type_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L93-105).
Both premises are delayed. Ownership keeps the cell vector and exact
freeability. Sharing keeps the fractured outer cell and converts the inner
interpretation after delayed access restores the caller mask and token. -/
theorem own_type_incl (n m : Nat) (source target : PackedType GF) :
    ⊢ (▷ ⌜n = m⌝) -∗ (▷ type_incl source target) -∗
      type_incl (packedOwnPtr n source) (packedOwnPtr m target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.own_type_incl n m source target

/-- Frozen `own_mono` at a fixed allocation size parameter. -/
theorem own_mono (E : ExternalCtx) (L : LocalCtx) (n : Nat) (source target : PackedType GF)
    (sub : subtype E L source target) : subtype E L (packedOwnPtr n source) (packedOwnPtr n target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.own_mono E L n source target sub

/-- Frozen [`box_type_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L149-159).
Use the delayed pointee-size equality for the two allocation sizes. -/
theorem box_type_incl (source target : PackedType GF) :
    ⊢ (▷ type_incl source target) -∗ type_incl (packedBox source) (packedBox target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.box_type_incl source target

theorem box_mono (E : ExternalCtx) (L : LocalCtx) (source target : PackedType GF)
    (sub : subtype E L source target) : subtype E L (packedBox source) (packedBox target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.box_mono E L source target sub

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer
