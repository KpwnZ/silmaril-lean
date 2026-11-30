module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed Shared.UniqueRef

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen `uniq_bor_wf` (`uniq_bor.v:45–46`). Its own lifetime list
contains only the reference lifetime. The external context also carries
the pointee's well-formedness and outlives entries. -/
def cellUniqueRefWf (α : Lft) (ty : PackedType GF) (wf : TyWf ty) :
    TyWf (packedUniqueRef α ty) :=
  ⟨[α], wf.wfE ++ ty_outlives_E wf α⟩

/-- Both the argument and result contribute their `uniq_bor_wf` entries
to the frozen `FP_wf` signature with empty declared external context. -/
noncomputable def cellGetMutParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 1 :=
  cellUnaryParams (packedUniqueRef α (cellType ty)) (packedUniqueRef α ty)
    (cellUniqueRefWf α (cellType ty) (cellWf ty wf)) (cellUniqueRefWf α ty wf)

noncomputable def cellGetMutType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (cellGetMutParams ty wf)

/-- Frozen `cell_get_mut` is the same identity-return closure as `cell_new`. -/
def cellGetMut : Value := cellNew

/-- Both unique references own an ordinary borrow of exactly the same
`ownedCells` predicate at the same lifetime. The size-one box, pointer,
and freeability are identical as well. -/
theorem cell_get_mut_box (ty : PackedType GF) (α : Lft) :
    packedBox (packedUniqueRef α (cellType ty)) = packedBox (packedUniqueRef α ty) := by
  change boxOwnership 1 (uniqOwnership α (cellType ty).own) = boxOwnership 1 (uniqOwnership α ty.own)
  rfl

def cellGetMutCleanup (k r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 r) (.letIn .anon endLifetimeExpr (.app k []))

def cellGetMutWrite (k r ptr : Expr) : Expr :=
  .letIn .anon (.write .na1 ptr (.lit (.int 1))) (cellGetMutCleanup k r)

def cellGetMutAfterCall (k r : Expr) : Expr :=
  .letIn (.named "ptr") (.read .na1 r) (cellGetMutWrite k r (.var "ptr"))

/-- Call the library and use its returned box. The call ends its own
lifetime first. The client ends the outer borrow only after the write. -/
def cellGetMutWriteEnd (k arg : Expr) : Expr :=
  letCall cellGetMut.toExpr [arg] (.named "result")
    (cellGetMutAfterCall k (.var "result"))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
