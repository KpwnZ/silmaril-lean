module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Both fields of frozen `Copy` (`type.v:392–402`) on a packed type.
The loan reserves exactly the layout footprint from the thread-local pool. -/
structure PackedCopy (ty : PackedType GF) : Prop where
  own_copy : OwnershipCopy ty.own
  copy_shr_acc (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp) (E F : CoPset) :
    ↑lftN ∪ ↑shrN ⊆ E → shrLocsE l (ty.size + 1) ⊆ F →
    ⊢ lftCtx -∗ ty.shared κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l ty.size) ∗
          (▷ copyCellsAt ty.own l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l ty.size) -∗
            (▷ copyCellsAt ty.own l r tid) ={E}=∗
              NonAtomicInvariant.own tid F ∗ lft_tok G.atomicName q κ)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
