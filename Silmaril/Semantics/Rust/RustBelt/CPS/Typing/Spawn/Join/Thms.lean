module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Join.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnJoin

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

/-- Frozen `join_spec` (`lang/lib/spawn.v:97–116`) with an explicit
caller frame. The loop consumes the handle, takes the result once, and
frees the two protocol cells before returning. -/
theorem wp_join (c : Location) (result : Value → IProp GF) (frame : IProp GF) :
    ⊢ joinHandle c result -∗ frame -∗ WP (joinExpr c) {{ v, result v ∗ frame }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_join c result frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
