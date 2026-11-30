module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Protocol.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SpawnPublication

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI
open Operational (Location)

variable {GF : BundledGFunctors} [TokenG GF]
local bi (IProp GF)

/-- Install the false state of the frozen two-cell invariant and give out
the two exclusive handles. The caller supplies the initialized flag,
result cell, and full block freeability. -/
theorem alloc_spawn_protocol [LRustG GF] (E : CoPset) (c : Location) (old : Value)
    (result : Value → IProp GF) :
    ⊢ mapsto c 1 (completionValue false) -∗ mapsto (c.shift 1) 1 old -∗ freeable c 1 2 ={E}=∗
      finishHandle c result ∗ joinHandle c result :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.alloc_spawn_protocol E c old result

/-- Frozen `finish_spec` (`lang/lib/spawn.v:83–95`) with a framed
postcondition. The SC flag store closes the invariant with the exact
result cell, result ownership and exclusive writer token. -/
theorem wp_finish [TypeG GF] (c : Location) (v : Value) (result : Value → IProp GF)
    (frame : IProp GF) :
    ⊢ finishHandle c result -∗ result v -∗ frame -∗
      WP (Expr.app finishFn.toExpr [(Value.lit (.loc c)).toExpr, v.toExpr])
        {{ w, ⌜w = .lit .poison⌝ ∗ frame }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_finish c v result frame

/-- Discharge the actual fork child's finish contract at the parent-index
boxed result interpretation. The child pool is framed through publication. -/
theorem finish_result_publication [TypeG GF] (ty : Packed.PackedType GF)
    (parent : NaInvPoolName) (c : Location) :
    finishHandle c (fun r => packedBox ty parent [r]) ⊢
      spawnFinishResult ty parent finishFn (.lit (.loc c)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.finish_result_publication ty parent c

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
