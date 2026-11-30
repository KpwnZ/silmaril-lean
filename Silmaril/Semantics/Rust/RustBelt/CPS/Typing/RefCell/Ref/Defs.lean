module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

def oneReader : ReaderCount := ⟨⟨1, by decide⟩⟩

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

def refcellRefN : Namespace := refcellN .@ "ref"

noncomputable def refView (α ν β : Lft) (γ : GName) (ty original : PackedType GF)
    (tid : NaInvPoolName) (value count : Location) : IProp GF :=
  iprop(ty.shared (lft_intersect α ν) tid value ∗ lft_incl G.atomicName α β ∗
    naBorrow β tid refcellInvN (refcellInvariant tid count γ β original))

instance (α ν β : Lft) (γ : GName) (ty original : PackedType GF) (tid : NaInvPoolName)
    (value count : Location) : Persistent (refView α ν β γ ty original tid value count) := by
  unfold refView
  infer_instance

/-- One reader owns one count fragment and its matching fresh-lifetime fraction.
The pointee component is shared at the intersection. -/
noncomputable def refOwnership (α : Lft) (ty : PackedType GF) : Ownership GF
  | tid, [.lit (.loc value), .lit (.loc count)] =>
    iprop(∃ (ν : Lft) (q : Qp) (γ : GName) (β : Lft) (original : PackedType GF),
      refView α ν β γ ty original tid value count ∗
      lft_tok G.atomicName q ν ∗ readerFragment γ ν q oneReader)
  | _, _ => iprop(False)

/-- The guard's shared view retains its reader fragment in the separate
non-atomic namespace and fractures its pointer vector. -/
noncomputable def refShared (α : Lft) (ty : PackedType GF) (κ : Lft)
    (tid : NaInvPoolName) (l : Location) : IProp GF :=
  iprop(∃ (ν : Lft) (q : Qp) (γ : GName) (β : Lft) (original : PackedType GF)
      (value count : Location),
    lft_incl G.atomicName κ ν ∗
    fracturedBorrow κ (fun r => mapstoVec l r [.lit (.loc value), .lit (.loc count)]) ∗
    ▷ ty.shared (lft_intersect α ν) tid value ∗
    ▷ lft_incl G.atomicName α β ∗
    ▷ naBorrow β tid refcellInvN (refcellInvariant tid count γ β original) ∗
    naBorrow κ tid refcellRefN (readerFragment γ ν q oneReader))

instance (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (refShared α ty κ tid l) := by
  unfold refShared
  infer_instance

/-- The resources issued with one reader of the backing cell. -/
noncomputable def sharedReaderLoan (tid : NaInvPoolName) (base : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (q : Qp) : IProp GF :=
  iprop(ty.shared (lft_intersect β ν) tid (base.shift 1) ∗
    lft_tok G.atomicName q ν ∗ readerFragment γ ν q oneReader)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
