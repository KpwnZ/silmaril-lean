module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

def cellReplaceCleanup (n : Nat) (k c x r : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 c) (.letIn .anon (deleteExpr n x) (.app k [r]))

def cellReplaceCopies (n : Nat) (ptr x r tail : Expr) : Expr :=
  .letIn .anon (memcpyExpr r (.lit (.int n)) ptr)
    (.letIn .anon (memcpyExpr ptr (.lit (.int n)) x) tail)

def cellReplaceAfterRead (n : Nat) (k c x ptr : Expr) : Expr :=
  .letIn (.named "r") (newExpr n)
    (cellReplaceCopies n ptr x (.var "r") (cellReplaceCleanup n k c x (.var "r")))

/-- Frozen `cell_replace` with its `letalloc` expanded into `new` and
the first call to `memcpy`. -/
def cellReplaceBody (n : Nat) (k c x : Expr) : Expr :=
  .letIn (.named "c'") (.read .na1 c) (cellReplaceAfterRead n k c x (.var "c'"))

def cellReplace (n : Nat) : Value :=
  .recursive .anon [.named "return", .named "c", .named "x"]
    (cellReplaceBody n (.var "return") (.var "c") (.var "x")) rfl

/-- Frozen `FP_wf` groups argument well-formedness entries before argument
outlives entries. The reference contributes the function lifetime's
inclusion in its borrow lifetime through `shr_bor_wf`. -/
noncomputable def cellReplaceParams (ty : PackedType GF) (wf : TyWf ty) (α : Lft) :
    FunctionParams GF 2 :=
  let ref := sharedRef α (cellType ty)
  let rWf := sharedRefWf α (cellType ty) (cellWf ty wf)
  ⟨fun κ => (rWf.wfE ++ wf.wfE) ++ (ty_outlives_E rWf κ ++ ty_outlives_E wf κ) ++
      wf.wfE ++ ty_outlives_E wf κ, #v[ref, ty], ty⟩

/-- The frozen `fn(∀ α, ∅; &shr{α}(Cell<T>), T) → T` is a simple type.
Its one value carries the guarded binary function contract. -/
noncomputable def cellReplaceType (ty : PackedType GF) (wf : TyWf ty) : PackedType GF :=
  let own := functionOwnership (cellReplaceParams ty wf)
  let layout : FracturedCopyLayout GF :=
    ⟨1, own, by
      intro tid vs
      iunfold own, functionOwnership
      iintro ⟨%_, %_, %_, %_, %_, %eq, _⟩
      ipureintro
      exact congrArg List.length eq, by
      intro tid vs
      unfold own functionOwnership
      infer_instance⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

/-- The two-cell integer payload used by the replacement client. -/
def cellIntegerPairOwnership : Ownership GF := fun _ vs =>
  iprop(⌜∃ a b : Int, vs = [.lit (.int a), .lit (.int b)]⌝)

noncomputable def cellIntegerPair : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨2, cellIntegerPairOwnership, by
      intro tid vs
      iunfold cellIntegerPairOwnership
      iintro %shape
      obtain ⟨_, _, rfl⟩ := shape
      ipureintro
      rfl, by
      intro tid vs
      unfold cellIntegerPairOwnership
      infer_instance⟩
  packPointee (copyLayoutSharing layout) 2 layout.own_size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
