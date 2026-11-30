module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref

/-!
Frozen reader guard at
[`ref.v:9–72`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref.v#L9-72)
(SHA-256 `0d547fa424b55e59162375ad025f8a92ede86ee4c5221a985d3d533e5b04e980`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

theorem ref_own_size (α : Lft) (ty : PackedType GF) :
    OwnershipHasSize (refOwnership α ty) 2 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_own_size α ty

/-- Sharing the reader guard preserves the pointer loan, the original
invariant view, and the single reader fragment under its own namespace. -/
theorem ref_share (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refOwnership α ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ refShared α ty κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_share α ty κ tid l q E hE

theorem ref_shared_shorten (α : Lft) (ty : PackedType GF) (κ κ' : Lft)
    (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ refShared α ty κ tid l -∗ refShared α ty κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_shared_shorten α ty κ κ' tid l

/-- Frozen reader guard, with packed ownership and sharing at a fixed thread index. -/
@[expose] noncomputable def refType (α : Lft) (ty : PackedType GF) : PackedType GF :=
  packPointee {
    own := refOwnership α ty
    shared := refShared α ty
    shared_persistent := fun _ _ _ => inferInstance
    share := ref_share α ty
    shorten := ref_shared_shorten α ty
  } 2 (ref_own_size α ty)

@[expose] def refWf (α : Lft) (ty : PackedType GF) (wf : TyWf ty) : TyWf (refType α ty) :=
  ⟨[α], wf.wfE ++ ty_outlives_E wf α⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
