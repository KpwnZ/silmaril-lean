module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]

/-- Fractured layouts satisfy both frozen Copy fields. -/
theorem packed_copy_of_layout (layout : FracturedCopyLayout GF) :
    PackedCopy (packPointee (copyLayoutSharing layout) layout.size layout.own_size) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.packed_copy_of_layout layout

/-- Frozen [`cell_copy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/cell.v#L53-75).
The positive layout branch keeps the same registered loan open. The zero
layout branch closes it immediately and lends empty points-to and a copy
of the persistent value ownership. -/
theorem cell_copy (ty : PackedType GF) (copy : PackedCopy ty) : PackedCopy (cellType ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.cell_copy ty copy

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
