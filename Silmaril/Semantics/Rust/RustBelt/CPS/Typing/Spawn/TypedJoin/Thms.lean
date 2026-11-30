module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedJoin.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnTypedJoin

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]

/-- Frozen `join_type` (`typing/lib/spawn.v:116–137`) for the actual boxed
join closure. The typed argument contains the exclusive protocol handle. -/
theorem join_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal joinBoxFn (joinFunctionType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.join_type ty wf

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
