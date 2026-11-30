module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefMut.Drop.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.OFE Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]

def refDropAfterCount (count n tail : Expr) : Expr :=
  .letIn .anon (.write .na1 count (.binOp .minus n (.lit (.int 1))))
    (.letIn .anon endLifetimeExpr tail)

def refDropCountThen (count tail : Expr) : Expr :=
  .letIn (.named "n") (.read .na1 count) (refDropAfterCount count (.var "n") tail)

/-- Frozen reader drop loads both the count pointer and its integer count. -/
def refDropBody (ret x : Expr) : Expr :=
  .letIn (.named "rc") (.read .na1 (productOffsetPath x 1))
    (refDropCountThen (.var "rc") (refmutDropCleanup ret x))

def refDrop : Value :=
  .recursive .anon [.named "return", .named "x"] (refDropBody (.var "return") (.var "x")) rfl

noncomputable def refDropParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 1 :=
  cellUnaryParams (refType α ty) packedUnit (refWf α ty wf) ⟨[], []⟩

noncomputable def refDropType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  cellFunctionType (refDropParams ty wf)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
