module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Client.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductClient

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Split fields of widths one, zero, and two. Retype the third field
with a real tag write, merge all fields, and delete the reconstructed block.
The continuation receives the original frame and lifetime context. -/
theorem split_write_merge_delete (E : ExternalCtx) (L : LocalCtx) (p k : Value)
    (frame : TypeCtxEntry GF) :
    let ret : ContCtxEntry GF := ⟨k, L, 0, fun _ => [frame]⟩
    (⊢ typedBody E L [ret]
      [frame, .hasty p.toExpr (ownProductPointer 3 (packedProduct (beforeFields (GF := GF))))]
      (splitWriteMergeDelete p k)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ProductClient.split_write_merge_delete E L p k frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ProductClient
