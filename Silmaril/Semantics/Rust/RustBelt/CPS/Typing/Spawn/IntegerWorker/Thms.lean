module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.IntegerWorker.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnIntegerWorker

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- The actual CPS worker returns its owned integer environment as the result. -/
theorem int_call_once_typed :
    TypedVal intCallOnce (packedUnaryFunction
      (spawnCallOnceParams (spawnInteger (GF := GF)) spawnInteger spawnIntegerWf spawnIntegerWf)).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.int_call_once_typed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
