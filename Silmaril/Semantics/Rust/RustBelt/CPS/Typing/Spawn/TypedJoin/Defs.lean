module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.FunctionType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]

/-- The singleton `FP_wf` from frozen `function.v:11–16` for
`fn(∅; join_handle ty) → ty`. The declared external context is empty.
Both the handle and result contribute well-formedness and outlives entries. -/
noncomputable def joinFunctionParams (ty : PackedType GF) (wf : TyWf ty) :
    FunctionParams GF 1 :=
  let handleWf := joinHandleWf ty wf
  ⟨fun κ => handleWf.wfE ++ ty_outlives_E handleWf κ ++ wf.wfE ++ ty_outlives_E wf κ,
    Vector.singleton (joinHandleType ty), ty⟩

/-- The packed function type of the frozen polymorphic join. -/
noncomputable def joinFunctionType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  packedUnaryFunction (joinFunctionParams ty wf)

/-- Frozen `fn_wf` (`function.v:39–45`) carries no lifetime metadata. -/
def joinFunctionWf (ty : PackedType GF) (wf : TyWf ty) : TyWf (joinFunctionType ty wf) :=
  ⟨[], []⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
