module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

def cellGetCleanup (k x r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 x) (.app k [r])

def cellGetCopy (n : Nat) (k x ptr r : Expr) : Expr :=
  .letIn .anon (memcpyExpr r (.lit (.int n)) ptr) (cellGetCleanup k x r)

def cellGetAfterRead (n : Nat) (k x ptr : Expr) : Expr :=
  .letIn (.named "r") (newExpr n) (cellGetCopy n k x ptr (.var "r"))

/-- Frozen `cell_get` with `letalloc` expanded into `new` and `memcpy`. -/
def cellGetBody (n : Nat) (k x : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 x) (cellGetAfterRead n k x (.var "x'"))

def cellGet (n : Nat) : Value :=
  .recursive .anon [.named "return", .named "x"]
    (cellGetBody n (.var "return") (.var "x")) rfl

noncomputable def cellGetParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) : FunctionParams GF 1 :=
  cellUnaryParams (sharedRef α (cellType ty)) ty (sharedRefWf α (cellType ty) (cellWf ty wf)) wf

noncomputable def cellGetType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (cellGetParams ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
