module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

/-- Frozen `Option` is the sum with unit at tag zero and the guard at tag one. -/
noncomputable def refmutOptionVariants (α : Lft) (ty : PackedType GF) : List (PackedType GF) :=
  [packedUnit, refmutType α ty]

noncomputable def refmutOption (α : Lft) (ty : PackedType GF) : PackedType GF :=
  packedSum (refmutOptionVariants α ty)

def refmutOptionWf (α : Lft) (ty : PackedType GF) (wf : TyWf ty) : TyWf (refmutOption α ty) :=
  ⟨(refmutWf α ty wf).lfts, (refmutWf α ty wf).wfE⟩

def refcellAcquireCleanup (ret x r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 x) (.app ret [r])

def refcellAcquireSome (k r guard : Expr) : Expr :=
  .letIn .anon (sumMemcpyExpr 1 2 r guard)
    (.letIn .anon (deleteExpr 2 guard) (.app k []))

def refcellAcquireNone (k r : Expr) : Expr :=
  .letIn .anon (sumUnitExpr 0 r) (.app k [])

def refmutInitialize (base guard tail : Expr) : Expr :=
  .letIn .anon (.write .na1 guard (productOffsetPath base 1))
    (.letIn .anon (.write .na1 (productOffsetPath guard 1) base) tail)

def refcellAcquireSuccess (k r base : Expr) : Expr :=
  .letIn (.named "ref") (newExpr 2)
    (refmutInitialize base (.var "ref") (refcellAcquireSome k r (.var "ref")))

def refcellAcquireDispatch (k r base : Expr) : Expr :=
  .letIn (.named "n") (.read .na1 base)
    (.case (.binOp .eq (.var "n") (.lit (.int 0))) [
      refcellAcquireNone k r,
      .letIn .anon (.write .na1 base (.lit (.int (-1)))) (refcellAcquireSuccess k r base)])

def refcellAcquireRead (k r x : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 x) (refcellAcquireDispatch k r (.var "x'"))

def refcellAcquireWithCont (ret x r : Expr) : Expr :=
  Expr.letCont (.named "k") [] (refcellAcquireCleanup ret x r) (refcellAcquireRead (.var "k") r x)

/-- Actual `refcell_try_borrow_mut` from the frozen library. -/
def refcellAcquireBody (ret x : Expr) : Expr :=
  .letIn (.named "r") (newExpr 3) (refcellAcquireWithCont ret x (.var "r"))

def refcellTryBorrowMut : Value :=
  .recursive .anon [.named "return", .named "x"]
    (refcellAcquireBody (.var "return") (.var "x")) rfl

noncomputable def refcellAcquireParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 1 :=
  let src := sharedRef α (refcellType ty)
  cellUnaryParams src (refmutOption α ty) (sharedRefWf α (refcellType ty) (refcellWf ty wf))
    (refmutOptionWf α ty wf)

noncomputable def refcellAcquireType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (refcellAcquireParams ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
