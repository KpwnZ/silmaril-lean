module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Acquire
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.AcquireOption

/-!
Frozen boxed exclusive acquisition at
[`refcell_code.v:226–304`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L226-304)
(SHA-256 `5417678cc9c758527a954bbfe45c5beb694543fd4cd5b7adbee452ff93d08e60`).
The result follows
[`option.v:5–12`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/option.v#L5-12)
(SHA-256 `4e0f2a6816eb845290146f132725e42ab4c8b645d14f1358d0412fec71113ae9`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- The two real field stores assemble a boxed guard from the exclusive loan,
the two allocation cells, and the guard block's exact freeability. -/
theorem wp_refmut_initialize (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (base guard : Location) (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ boxOwnership 2 (uninitOwnership 2) tid [.lit (.loc guard)] -∗
      refmutOwnership α ty tid [.lit (.loc (base.shift 1)), .lit (.loc base)] -∗
      (packedBox (refmutType α ty) tid [.lit (.loc guard)] -∗ WP tail {{ post }}) -∗
      WP (refmutInitialize (.lit (.loc base)) (.lit (.loc guard)) tail) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_initialize α ty tid base guard tail closed post

/-- Allocate and initialize the guard, move it into the tagged result,
and free the temporary block before jumping to the common continuation. -/
theorem wp_refcell_success (E : ExternalCtx) (L : LocalCtx) (α : Lft) (ty : PackedType GF)
    (tid : NaInvPoolName) (k r : Value) (base : Location) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      refmutOwnership α ty tid [.lit (.loc (base.shift 1)), .lit (.loc base)] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refmutOption α ty) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireSuccess k.toExpr r.toExpr (.lit (.loc base))) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_success E L α ty tid k r base post

/-- For an opened nonzero state, run the real dispatch and None construction.
Closing consumes the same heap cell, authority and loan branch seen by the read.
The success continuation needs no proof in this case. -/
theorem wp_refcell_busy_option_open (E : ExternalCtx) (L : LocalCtx) (α β : Lft)
    (ty : PackedType GF) (tid : NaInvPoolName) (base : Location) (γ : GName)
    (s : RefCellState) (nonzero : stateCount s ≠ 0) (q : Qp)
    (k r : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ ▷ mapsto base 1 (.lit (.int (stateCount s))) -∗
      ▷ countAuthority γ s -∗ ▷ refcellBranch tid base β ty s -∗
      NonAtomicInvariant.own tid (⊤ \ ↑refcellInvN) -∗
      (▷ refcellInvariant tid base γ β ty -∗ NonAtomicInvariant.own tid (⊤ \ ↑refcellInvN) ={⊤}=∗
        lft_tok G.atomicName q α ∗ NonAtomicInvariant.own tid ⊤) -∗
      (lft_tok G.atomicName q α ={⊤}=∗ localCtx L) -∗
      boxOwnership 3 (uninitOwnership 3) tid [r] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox (refmutOption α ty) tid [r] -∗
        WP (Expr.app k.toExpr []) {{ post }}) -∗
      WP (refcellAcquireDispatch k.toExpr r.toExpr (.lit (.loc base))) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_busy_option_open
    E L α β ty tid base γ s nonzero q k r post

/-- The actual CPS application at a live local lifetime transfers a boxed
Option and the original pool and lifetime context to its continuation. -/
theorem wp_refcell_acquire_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (ret x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (sharedRef α (refcellType ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox (refmutOption α ty) tid [r] -∗ WP (Expr.app ret.toExpr [r.toExpr]) {{ _v, ⌜True⌝ }}) -∗
      WP (Expr.app refcellTryBorrowMut.toExpr [ret.toExpr, x.toExpr]) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_call α ty tid ret x

/-- Frozen `refcell_try_borrow_mut_type` for arbitrary well-formed packed
pointees and the actual allocation, case, continuation and cleanup code. -/
theorem refcell_try_borrow_mut_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refcellTryBorrowMut (refcellAcquireType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_try_borrow_mut_type ty wf

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
