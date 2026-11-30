module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed Shared

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

/-- The singleton `FP_wf` from frozen `function.v:11–16` for
`fn(∅; join_handle ty) → ty`. The declared external context is empty.
Both the handle and result contribute well-formedness and outlives entries. -/
noncomputable def joinFunctionParams (ty : PackedType GF) (wf : TyWf ty) :
    FunctionParams GF 1 :=
  let handleWf := joinHandleWf ty wf
  ⟨fun κ => handleWf.wfE ++ ty_outlives_E handleWf κ ++ wf.wfE ++ ty_outlives_E wf κ,
    Vector.singleton (joinHandleType ty), ty⟩

/-- The frozen `fn` uses the simple type embedding. Its ownership remains
the guarded recursive-value contract and its sharing uses the actual
fractured singleton representation. -/
noncomputable def joinFunctionType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    { size := 1
      own := functionOwnership (fun _ : Unit => joinFunctionParams ty wf)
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

/-- Frozen `fn_wf` (`function.v:39–45`) carries no lifetime metadata. -/
def joinFunctionWf (ty : PackedType GF) (wf : TyWf ty) : TyWf (joinFunctionType ty wf) :=
  ⟨[], []⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
