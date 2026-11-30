module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]

theorem cell_get_mut_own (ty : PackedType GF) (wf : TyWf ty) (tid : NaInvPoolName) :
    ⊢ functionOwnership (cellGetMutParams ty wf) tid [cellGetMut] :=
  cell_identity_own (cellGetMutParams ty wf) (cell_get_mut_box ty) tid

theorem cell_get_mut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal cellGetMut (cellGetMutType ty wf).own :=
  cell_identity_typed (cellGetMutParams ty wf) (cell_get_mut_box ty)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
