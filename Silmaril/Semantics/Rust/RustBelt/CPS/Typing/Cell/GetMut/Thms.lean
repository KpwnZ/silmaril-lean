module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed Shared.UniqueRef

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`cell_get_mut_type`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/cell.v#L108-119)
(SHA-256 `9c0abc9598c84a78b5bb6591bc505f31d75c60da595edea9e79d26c97f3169cc`).
The identity closure passes the same unique-reference box to its continuation. -/
theorem cell_get_mut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellGetMut (cellGetMutType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_get_mut_type ty wf

/-- Guarded function ownership used by the CPS call rules. -/
theorem cell_get_mut_own (ty : PackedType GF) (wf : TyWf ty) (tid : NaInvPoolName) :
    ⊢ functionOwnership (cellGetMutParams ty wf) tid [cellGetMut] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_get_mut_own ty wf tid

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
