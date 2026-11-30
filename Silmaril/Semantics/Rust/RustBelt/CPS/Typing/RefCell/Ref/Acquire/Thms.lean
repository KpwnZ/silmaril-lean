module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Acquire.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderAcquire
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderBoxAcquire

/-!
Frozen reader acquisition at
[`refcell_code.v:119–223`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L119-223)
(SHA-256 `5417678cc9c758527a954bbfe45c5beb694543fd4cd5b7adbee452ff93d08e60`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Register the first reader after the actual zero-to-one store. -/
theorem refcell_reader_start (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β : Lft) (ty : PackedType GF) (p : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ mapsto l 1 (.lit (.int 1)) -∗ countAuthority γ none -∗ refcellPayload β tid l ty -∗
      lft_tok G.atomicName p β ={E}=∗ ∃ ν : Lft, refcellInvariant tid l γ β ty ∗
        sharedReaderLoan tid l γ β ν ty (1 : Qp).half ∗ lft_tok G.atomicName p β :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_reader_start tid l γ β ty p E hE

/-- Register one more reader by splitting the existing lifetime reserve.
The already issued fragments stay valid. -/
theorem refcell_reader_add (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (q : Qp) (n : ReaderCount) (E : CoPset) :
    ⊢ mapsto l 1 (.lit (.int (stateCount (readingState ν q n) + 1))) -∗
      countAuthority γ (readingState ν q n) -∗ refcellBranch tid l β ty (readingState ν q n) ={E}=∗
      ∃ p : Qp, refcellInvariant tid l γ β ty ∗ sharedReaderLoan tid l γ β ν ty p :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_reader_add tid l γ β ν ty q n E

/-- The source's writer test, count increment, and authoritative loan.
Both continuations receive the original lifetime fraction and pool. -/
theorem wp_refcell_acquire_reader_count (ty : PackedType GF) (α : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ refcellShared ty α tid l -∗ lft_tok G.atomicName q α -∗
      NonAtomicInvariant.own tid F -∗
      ((refOwnership α ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] -∗
        lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP success {{ post }}) ∧
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }})) -∗
      WP (refcellReaderDispatch (.lit (.loc l)) success busy) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_reader_count
    ty α tid l q F hF success busy successClosed busyClosed post

/-- Invoke the actual reader acquire closure at a live local lifetime.
Its continuation receives the boxed Option, original pool, and local context. -/
theorem wp_refcell_reader_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (ret x : Value) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (sharedRef α (refcellType ty)) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox (refOption α ty) tid [r] -∗ WP (Expr.app ret.toExpr [r.toExpr]) {{ _v, ⌜True⌝ }}) -∗
      WP (Expr.app refcellTryBorrow.toExpr [ret.toExpr, x.toExpr]) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_reader_call α ty tid ret x

/-- Frozen boxed `refcell_try_borrow_type` for arbitrary well-formed packed
pointees. The Some arm moves a reader guard into the tagged result. -/
theorem refcell_try_borrow_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refcellTryBorrow (refcellReaderType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_try_borrow_type ty wf

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
