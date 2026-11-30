module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.AcquireClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Execute the actual acquire closure and inspect the boxed tag. Some moves
the guard out, deletes the Option, and calls the frozen drop closure. None
deletes the Option with its padding. -/
theorem wp_refcell_acquire_case_drop (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName) (x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (sharedRef α (refcellType ty)) tid [x] -∗
      WP (refcellAcquireCaseDrop x) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_case_drop α ty tid x

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
