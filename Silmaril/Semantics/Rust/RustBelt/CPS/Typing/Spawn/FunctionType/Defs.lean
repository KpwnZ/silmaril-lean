module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The frozen `fn` uses the simple type embedding. Its ownership remains
the guarded recursive-value contract and its sharing uses the actual
fractured singleton representation. -/
noncomputable def packedUnaryFunction (sig : FunctionParams GF 1) : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    { size := 1
      own := functionOwnership (fun _ : Unit => sig)
      own_size := by
        intro tid vs
        iunfold functionOwnership
        iintro ⟨%_, %_, %_, %_, %_, %eq, _⟩
        ipureintro
        exact congrArg List.length eq
      own_copy := by
        intro tid vs
        unfold functionOwnership
        infer_instance }
  packPointee (copyLayoutSharing layout) 1 layout.own_size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
