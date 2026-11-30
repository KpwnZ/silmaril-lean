module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMutClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Register the owned Boolean Cell at a fresh singleton lifetime. Call the
actual library function, store true through the returned unique reference,
and free the reference box. The outer `Endlft` recovers the original Cell's
contents ownership and full one-cell freeability, with the same pool and
frame. -/
theorem wp_cell_get_mut_write_end (tid : NaInvPoolName) (c b : Location) (k : Value)
    (frame : TypeCtxEntry GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ packedBox (cellType boolPacked) tid [.lit (.loc c)] -∗
      ▷ mapstoVec b 1 [.lit (.loc c)] -∗ ▷ freeable b 1 1 -∗ typeCtxEntry tid frame -∗
      (NonAtomicInvariant.own tid ⊤ -∗ ▷ ownedCells c boolPacked.own tid -∗ ▷ freeable c 1 1 -∗
        typeCtxEntry tid frame -∗ WP (Expr.app k.toExpr []) {{ _v, True }}) -∗
      WP (cellGetMutWriteEnd k.toExpr (.lit (.loc b))) {{ _v, True }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_cell_get_mut_write_end tid c b k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
