module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow CPS.Typing.Packed
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem write_own (E : ExternalCtx) (L : LocalCtx) (n : Nat) (before after : PackedType GF)
    (size : after.size = before.size) :
    ⊢ typedWrite E L (ownPtrOwnership n before.size before.own) after.size after.own
      (ownPtrOwnership n after.size after.own) := by
  iunfold typedWrite
  iintro !> %v %tid %F %qL _ _ _ HL Hptr
  cases v
  case' lit lit => cases lit
  case lit.loc l =>
    iunfold ownPtrOwnership at Hptr
    icases Hptr with ⟨Hcontents, Hfree⟩
    iunfold ownedCells at Hcontents
    icases Hcontents with ⟨%vs, Hcells, Hown⟩
    have sized : before.own tid vs ⊢ ⌜vs.length = before.size⌝ := before.property.2.1 tid vs
    ihave Hsize : iprop(▷ ⌜vs.length = before.size⌝) $$ [Hown]
    · inext
      iapply sized $$ Hown
    imod Hsize with %len
    imod Hcells with Hcells
    imodintro
    iexists l, vs
    isplitl []
    · ipureintro
      exact ⟨len.trans size.symm, rfl⟩
    iframe Hcells
    iintro Hnew
    imodintro
    iframe HL
    isimp only [ownPtrOwnership, size]
    iframe Hnew Hfree
  all_goals
    iunfold ownPtrOwnership at Hptr
    icases Hptr with ⟨⟩

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
