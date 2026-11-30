module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Drop.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderRelease
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.RefDrop

/-!
Frozen reader validity and release at
[`ref_code.v:13–43,146–204`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/ref_code.v#L146-204)
(SHA-256 `3335a0427c5afa4a4baf1046336cf4b24bc63fea012a00d96c144a297903fc99`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.OFE Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Read the count, subtract one, and run the reader's release step.
The close returns the caller's original fraction and pool. -/
theorem wp_ref_drop_count (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (value l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      refOwnership α ty tid [.lit (.loc value), .lit (.loc l)] -∗
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP tail {{ post }}) -∗
      WP (refDropCountThen (.lit (.loc l)) tail) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_drop_count
    α ty tid value l q F hF tail closed post

/-- Dropping one of two readers leaves the other reader's token and fragment,
the backing loan, and both the heap and authoritative count at one. -/
theorem wp_ref_drop_two_to_one_open (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (released kept : Qp) :
    ⊢ ▷ mapsto l 1 (.lit (.int 2)) -∗
      ▷ countAuthority γ (readingState ν (released + kept) (oneReader + oneReader)) -∗
      ▷ refcellBranch tid l β ty (readingState ν (released + kept) (oneReader + oneReader)) -∗
      lft_tok G.atomicName released ν -∗ readerFragment γ ν released oneReader -∗
      lft_tok G.atomicName kept ν -∗ readerFragment γ ν kept oneReader -∗
      WP (refDropCountThen (.lit (.loc l)) (.lit (.int 1))) {{ v,
        ⌜v = .lit (.int 1)⌝ ∗ mapsto l 1 (.lit (.int 1)) ∗
          countAuthority γ (readingState ν kept oneReader) ∗
          refcellBranch tid l β ty (readingState ν kept oneReader) ∗
          lft_tok G.atomicName kept ν ∗ readerFragment γ ν kept oneReader }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_drop_two_to_one_open tid l γ β ν ty released kept

/-- The actual CPS application of boxed reader drop returns boxed unit to
the continuation with the original caller context and pool. -/
theorem wp_ref_drop_call (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (k x : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
      packedBox (refType α ty) tid [x] -∗
      (∀ r : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(α, [])] -∗
        packedBox packedUnit tid [r] -∗ WP (Expr.app k.toExpr [r.toExpr]) {{ post }}) -∗
      WP (Expr.app refDrop.toExpr [k.toExpr, x.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_ref_drop_call α ty tid k x post

/-- Frozen boxed `ref_drop_type` for all well-formed packed pointees. -/
theorem ref_drop_type (ty : PackedType GF) (wf : TyWf ty) :
    TypedVal refDrop (refDropType ty wf).own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ref_drop_type ty wf

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
