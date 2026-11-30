module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

def refmutDropReturn (k : Expr) : Expr :=
  .letIn (.named "r") (newExpr 0) (.app k [.var "r"])

def refmutDropCleanup (k x : Expr) : Expr :=
  .letIn .anon (deleteExpr 2 x) (refmutDropReturn k)

def refmutDropAfterRead (k x count : Expr) : Expr :=
  .letIn .anon (.write .na1 count (.lit (.int 0)))
    (.letIn .anon endLifetimeExpr (refmutDropCleanup k x))

/-- Frozen `refmut_drop` reads the second field, releases the loan, then frees
the two-field box and passes a zero-width box to its continuation. -/
def refmutDropBody (k x : Expr) : Expr :=
  .letIn (.named "rc") (.read .na1 (productOffsetPath x 1))
    (refmutDropAfterRead k x (.var "rc"))

def refmutDrop : Value :=
  .recursive .anon [.named "return", .named "x"]
    (refmutDropBody (.var "return") (.var "x")) rfl

noncomputable def refmutDropParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 1 :=
  cellUnaryParams (refmutType α ty) packedUnit (refmutWf α ty wf) ⟨[], []⟩

noncomputable def refmutDropType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (refmutDropParams ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
