module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.State
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Exclusive
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Access
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Client

/-!
Frozen RefCell exclusive count protocol at `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`.

- [`refcell.v:8–50`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell.v#L8-50)
  (SHA-256 `b1e7d43e1b62b07b77b1368ba9f149918a85eece293b64efaf009eef6824cc2a`).
- [`refcell_code.v:226–304`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refcell_code.v#L226-304)
  (SHA-256 `5417678cc9c758527a954bbfe45c5beb694543fd4cd5b7adbee452ff93d08e60`).
- [`refmut.v:22–31`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut.v#L22-31)
  (SHA-256 `184169beab9a8137126bdc9ca9b3f74a26d43547bb334d499a856c7b14fa1c2e`).
- [`refmut_code.v:104–149`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lib/refcell/refmut_code.v#L104-149)
  (SHA-256 `dddf7af48d590d16f8342a96996135ffed8a1efd31b960755562a13ea16e006c`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.Std Lifetime Packed
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

/-- Allocate the idle authority. -/
theorem count_initialize : ⊢ |==> ∃ γ : GName, countAuthority (GF := GF) γ none :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.count_initialize

/-- Allocate the writer fragment and change the empty authority. -/
theorem count_acquire (γ : GName) (ν : Lft) :
    ⊢ countAuthority (GF := GF) γ none ==∗
      countAuthority γ (writingState ν) ∗ writerFragment γ ν :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.count_acquire γ ν

/-- Consume the matching writer fragment and return empty authority. -/
theorem count_release (γ : GName) (ν : Lft) :
    ⊢ countAuthority (GF := GF) γ (writingState ν) -∗ writerFragment γ ν ==∗
      countAuthority γ none :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.count_release γ ν

/-- A live writer fragment fixes the authoritative state and agreed lifetime. -/
theorem writer_matches_authority (γ : GName) (s : RefCellState) (ν : Lft) :
    ⊢ countAuthority (GF := GF) γ s -∗ writerFragment γ ν -∗ ⌜s = writingState ν⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.writer_matches_authority γ s ν

/-- The same count admits at most one writer fragment. -/
theorem writer_writer_excluded (γ : GName) (ν ν' : Lft) :
    ⊢ writerFragment (GF := GF) γ ν -∗ writerFragment γ ν' -∗ False :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.writer_writer_excluded γ ν ν'

/-- The same count excludes any fractional reader fragment while a writer holds it. -/
theorem writer_reader_excluded (γ : GName) (ν ν' : Lft) (q : Qp) (n : ReaderCount) :
    ⊢ writerFragment (GF := GF) γ ν -∗ readerFragment γ ν' q n -∗ False :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.writer_reader_excluded γ ν ν' q n

/-- Only the idle state encodes zero. -/
theorem state_count_eq_zero (s : RefCellState) : stateCount s = 0 ↔ s = none :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.state_count_eq_zero s

variable [G : TypeG GF]

/-- Register the count and contiguous payload of an idle RefCell in its non-atomic invariant. -/
theorem refcell_initialize (tid : NaInvPoolName) (l : Location) (β : Lft) (ty : PackedType GF)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int 0)) -∗ ▷ ownedCells (l.shift 1) ty.own tid ={E}=∗
      ∃ γ : GName, naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refcell_initialize tid l β ty E hE

/-- Execute the successful count store at the idle branch. Allocate the fresh lifetime and the
exclusive fragment, and reborrow the payload at the intersection. -/
theorem wp_refcell_acquire_zero (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : PackedType GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ refcellIdle tid l γ β ty -∗
      WP (acquireCountStore l) @ E {{ v,
        ⌜v = .lit .poison⌝ ∗ ∃ ν, refcellInvariant tid l γ β ty ∗ exclusiveLoan tid l γ β ν ty }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_zero tid l γ β ty E hE

/-- Execute the actual load, zero test and successful count store. Both continuations receive
the original lifetime fraction and pool at the original mask. Only the successful
continuation receives the exclusive loan. -/
theorem wp_refcell_acquire_count (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : PackedType GF) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) -∗
      lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗
      (∀ ν, exclusiveLoan tid l γ β ν ty -∗ lft_tok G.atomicName q β -∗
        NonAtomicInvariant.own tid F -∗ WP success {{ post }}) -∗
      (lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }}) -∗
      WP (acquireCountThen l success busy) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_acquire_count
    tid l γ β ty q F hF success busy successClosed busyClosed post

/-- Assemble the frozen owned guard fields at the payload and count addresses, shortening only
the borrow lifetime. -/
theorem refmut_from_exclusive_loan (α β ν : Lft) (tid : NaInvPoolName) (l : Location) (γ : GName)
    (ty : PackedType GF) :
    ⊢ lft_incl G.atomicName α β -∗ naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) -∗
      exclusiveLoan tid l γ β ν ty -∗
      refmutOwnership α ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.refmut_from_exclusive_loan α β ν tid l γ ty

/-- Execute the frozen count store and lifetime-ending marker with the actual guard resources.
The matching fragment is consumed and the original payload borrow restored before closing
the invariant. -/
theorem wp_refmut_release_count (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (value l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (tail : Expr) (closed : tail.Closed []) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗
      refmutOwnership α ty tid [.lit (.loc value), .lit (.loc l)] -∗
      (lft_tok G.atomicName q α -∗ NonAtomicInvariant.own tid F -∗ WP tail {{ post }}) -∗
      WP (releaseCountThen l tail) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refmut_release_count α ty tid value l q F hF tail closed post

/-- Use the count path, write through its short borrow and release the guard. The initial
controlled layout is a zero count and false Boolean payload. -/
theorem wp_refcell_bool_cycle (tid : NaInvPoolName) (l : Location) (β : Lft) (q : Qp)
    (F : CoPset) (hF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ ▷ mapstoVec l 1 [.lit (.int 0), .lit (.int 0)] -∗
      lft_tok G.atomicName q β -∗ NonAtomicInvariant.own tid F -∗
      WP (refcellBoolCycle l) {{ v, ⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
        lft_tok G.atomicName q β ∗ NonAtomicInvariant.own tid F }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.wp_refcell_bool_cycle tid l β q F hF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
