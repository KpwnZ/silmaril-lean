module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.FunctionType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen `cell` preserves the pointee layout and ownership. Its sharing
predicate keeps the exclusive borrow index in a thread-local invariant. -/
noncomputable def cellType (ty : PackedType GF) : PackedType GF :=
  let cell : PointeeSharing GF :=
    { own := ty.own
      shared := fun κ tid l => naBorrow κ tid (shrCellN l) (ownedCells l ty.own tid)
      shared_persistent := fun _ _ _ => inferInstance
      share := by
        intro κ tid l q E hE
        iintro _ Hbor Htok
        imod bor_na κ tid (shrCellN l) (ownedCells l ty.own tid) E hE $$ Hbor with Hshared
        imodintro
        iframe Hshared Htok
      shorten := fun κ' κ tid l =>
        na_bor_shorten κ κ' tid (shrCellN l) (ownedCells l ty.own tid) }
  packPointee cell ty.size (owned_size ty)

def cellWf (ty : PackedType GF) (wf : TyWf ty) : TyWf (cellType ty) := ⟨wf.lfts, wf.wfE⟩

/-- The empty declared context in the frozen unary signatures, elaborated
with both the argument and result well-formedness and outlives contexts. -/
def cellUnaryParams (source target : PackedType GF) (src : TyWf source) (dst : TyWf target) :
    FunctionParams GF 1 :=
  ⟨fun κ => src.wfE ++ ty_outlives_E src κ ++ dst.wfE ++ ty_outlives_E dst κ,
    Vector.singleton source, target⟩

/-- The frozen lifetime-polymorphic Cell functions are simple types.
Their one value carries the guarded function contract at every lifetime. -/
noncomputable def cellFunctionType {n : Nat} (fp : Lft → FunctionParams GF n) : PackedType GF :=
  let own := functionOwnership fp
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

def cellIdentityBody : Expr := .app (.var "return") [.var "x"]

/-- Both frozen definitions have the same CPS code, returning the argument box. -/
def cellNew : Value := .recursive .anon [.named "return", .named "x"] cellIdentityBody rfl

def cellIntoInner : Value := cellNew

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
