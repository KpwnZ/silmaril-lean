module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

/-- The source rejects counts at or below minus one. Success increments
the observed count before entering the guard-allocation continuation. -/
def refcellReaderDispatch (base success busy : Expr) : Expr :=
  .letIn (.named "n") (.read .na1 base)
    (.case (.binOp .le (.var "n") (.lit (.int (-1)))) [
      .letIn .anon (.write .na1 base (.binOp .plus (.var "n") (.lit (.int 1)))) success,
      busy])

noncomputable def refOption (α : Lft) (ty : PackedType GF) : PackedType GF :=
  packedSum [packedUnit, refType α ty]

def refOptionWf (α : Lft) (ty : PackedType GF) (wf : TyWf ty) : TyWf (refOption α ty) :=
  ⟨(refWf α ty wf).lfts, (refWf α ty wf).wfE⟩

def refcellReaderRead (k r x : Expr) : Expr :=
  .letIn (.named "x'") (.read .na1 x)
    (refcellReaderDispatch (.var "x'") (refcellAcquireSuccess k r (.var "x'")) (refcellAcquireNone k r))

def refcellReaderWithCont (ret x r : Expr) : Expr :=
  Expr.letCont (.named "k") [] (refcellAcquireCleanup ret x r) (refcellReaderRead (.var "k") r x)

/-- Actual shared acquisition from the frozen RefCell library. -/
def refcellReaderBody (ret x : Expr) : Expr :=
  .letIn (.named "r") (newExpr 3) (refcellReaderWithCont ret x (.var "r"))

def refcellTryBorrow : Value :=
  .recursive .anon [.named "return", .named "x"] (refcellReaderBody (.var "return") (.var "x")) rfl

noncomputable def refcellReaderParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 1 :=
  let src := sharedRef α (refcellType ty)
  cellUnaryParams src (refOption α ty) (sharedRefWf α (refcellType ty) (refcellWf ty wf))
    (refOptionWf α ty wf)

noncomputable def refcellReaderType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (refcellReaderParams ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
