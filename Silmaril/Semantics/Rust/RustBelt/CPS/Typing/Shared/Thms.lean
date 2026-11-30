module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.AtomicAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyLayout
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyRead
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.FracAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fractured
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Integer
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.IntegerAccess
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Read

/-!
The integer ownership and sharing laws follow
[`int.v:9–16`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/int.v#L9-16)
(SHA-256 `86977d35df74dd39495935e928ac1970f857a16e8ad795ddfbfa7748daf13571`)
and [`type.v:22–48,123–147`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L123-147)
(SHA-256 `044011bd867cb15e58b7cbf2a2e24876e198858d70010ede2f2e4b0b4f800110`).
The borrow storage follows
[`at_borrow.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v)
(SHA-256 `87760a92f5accfb55e20b0db74b34c42023aee723910aa2f400b63c973c02f5f`)
and [`frac_borrow.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v)
(SHA-256 `3a666623bdf8076e30c2b4666cdad5e3496d5c04022317f7c71be356f3130f07`).

The live token required by `ty_share` supports fracture introduction and
atomic access at `lftN`. The integer Copy accessor combines fractured
access with the non-atomic pool accessor, and the CPS read uses both
phases of the size-one non-atomic load.

The shared integer reference typing rules specialize frozen
[`shr_bor.v:10–17,85–97`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L85-97)
(SHA-256 `c8fc37ba42c25ec9b7827467b3e64830eb9fa85ebe7fbaac60b3c3f339df5074`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors}
local bi (IProp GF)

instance integerOwnership_persistent (tid : NaInvPoolName) (vs : List Value) :
    Persistent (integerOwnership (GF := GF) tid vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integerOwnership_persistent tid vs

theorem integer_ownership_has_size : OwnershipHasSize (integerOwnership (GF := GF)) 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_ownership_has_size

variable [G : TypeG GF]

instance lftAtomicBorrow_persistent (κ : Lft) (P : IProp GF) :
    Persistent (lftAtomicBorrow κ P) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.lftAtomicBorrow_persistent κ P

instance fracturedBorrow_persistent (κ : Lft) (φ : Qp → IProp GF) :
    Persistent (fracturedBorrow κ φ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fracturedBorrow_persistent κ φ

instance integerShared_persistent (κ : Lft) (tid : NaInvPoolName) (l : Location) :
    Persistent (integerShared (GF := GF) κ tid l) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integerShared_persistent κ tid l

/-- Source [`bor_share_lftN`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v#L40-46).
Deposit the stored index in a lifetime-namespace invariant and retain the
persistent slice description. Lean's invariant allocation allows any mask. -/
theorem bor_share_lftN (κ : Lft) (P : IProp GF) (E : CoPset) :
    ⊢ bor G.atomicName G.intersectionName κ P ={E}=∗ lftAtomicBorrow κ P :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.bor_share_lftN κ P E

/-- Frozen [`at_bor_acc_tok`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/at_borrow.v#L65-77)
at namespace `lftN`. The close restores the same registered slice, the caller's
mask and its exact lifetime fraction. -/
theorem at_bor_acc_tok (κ : Lft) (P : IProp GF) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ lftAtomicBorrow κ P -∗ lft_tok G.atomicName q κ ={E,E \ ↑lftN}=∗
      ▷ P ∗ (▷ P ={E \ ↑lftN,E}=∗ lft_tok G.atomicName q κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.at_bor_acc_tok κ P q E hE

/-- The token-backed live case of source
[`bor_fracture`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L39-54).
Store the full payload and fractional ghost name, and guard the original
borrow's death recovery by the complementary token condition. -/
theorem bor_fracture_tok (κ : Lft) (φ : Qp → IProp GF) (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (φ 1) -∗ lft_tok G.atomicName q κ ={E}=∗
      fracturedBorrow κ φ ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.bor_fracture_tok κ φ q E hE

/-- Source `frac_bor_shorten`. The outer inclusion changes while the
registered backing slice and its complementary token lifetime stay fixed. -/
theorem frac_bor_shorten (κ κ' : Lft) (φ : Qp → IProp GF) :
    ⊢ lft_incl G.atomicName κ κ' -∗ fracturedBorrow κ' φ -∗ fracturedBorrow κ φ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.frac_bor_shorten κ κ' φ

/-- Frozen [`frac_bor_acc`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/frac_borrow.v#L115-121).
A positive delayed fraction is lent at the caller's mask. Returning it
rejoins payload and ghost ownership and releases the exact lifetime token. -/
theorem frac_bor_acc (κ : Lft) (φ : Qp → IProp GF) [Fractional φ] (q : Qp) (E : CoPset)
    (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ fracturedBorrow κ φ -∗ lft_tok G.atomicName q κ ={E}=∗
      ∃ loan : Qp, (▷ φ loan) ∗ (▷ φ loan ={E}=∗ lft_tok G.atomicName q κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.frac_bor_acc κ φ q E hE

/-- Frozen `ty_shr_mono` for integer sharing. -/
theorem integer_shr_mono (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ integerShared κ tid l -∗ integerShared κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_shr_mono κ κ' tid l

/-- Frozen `ty_share` for primitive integers, with the source caller mask
and lifetime token unchanged by the share update. -/
theorem integer_share (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ integerShared κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_share κ tid l q E hE

/-- The primitive integer instance of frozen
[`Copy.copy_shr_acc`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L392-402).
The two-location premise follows the source's size-plus-one footprint.
The close restores the original pool mask and the exact caller token. -/
theorem integer_copy_shr_acc (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E) (hF : shrLocsE l 2 ⊆ F) :
    ⊢ lftCtx -∗ integerShared κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l 1) ∗
          (▷ integerCellsAt l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l 1) -∗
            (▷ integerCellsAt l r tid) ={E}=∗ NonAtomicInvariant.own tid F ∗
              lft_tok G.atomicName q κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.integer_copy_shr_acc κ tid l q E F hE hF

/-- A CPS two-phase non-atomic read through an existing shared integer
interpretation, with the original non-atomic pool and lifetime token returned. -/
theorem wp_integer_shared_read (κ : Lft) (tid : NaInvPoolName) (l : Location) (q : Qp)
    (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E) (hF : shrLocsE l 2 ⊆ F) :
    ⊢ lftCtx -∗ integerShared κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ -∗
        WP (Expr.read .na1 (.lit (.loc l))) @ E {{ v,
          integerOwnership tid [v] ∗ NonAtomicInvariant.own tid F ∗ lft_tok G.atomicName q κ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_integer_shared_read κ tid l q E F hE hF

instance shrIntOwnership_persistent (κ : Lft) (tid : NaInvPoolName) (vs : List Value) :
    Persistent (shrIntOwnership (GF := GF) κ tid vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.shrIntOwnership_persistent κ tid vs

theorem shr_int_ownership_has_size (κ : Lft) :
    OwnershipHasSize (shrIntOwnership (GF := GF) κ) 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.shr_int_ownership_has_size κ

/-- Frozen [`read_shr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L85-97)
for primitive integers. The read close restores the original local lifetime
fraction and pool mask, and retains the same shared reference ownership. -/
theorem read_shr_int (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (shrIntOwnership κ) integerOwnership (shrIntOwnership κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.read_shr_int E L κ alive

/-- The shared integer instance of frozen
[`type_deref_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L218-233).
The hasty entry supplies the path evaluation, then the CPS read restores the
reference at its original path and returns the integer at the result path. -/
theorem type_deref_shr_int_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (shrIntOwnership κ)]
      (.read .na1 p) (fun v => [.hasty p (shrIntOwnership κ), .hasty v.toExpr integerOwnership]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_deref_shr_int_path_instr E L κ alive p

/-- The shared integer instance of frozen
[`type_deref`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L235-242).
Extract the reference from the context, then type the substituted body with
the retained reference, the loaded integer and all residual entries. -/
theorem type_deref_shr_int_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrIntOwnership κ) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (shrIntOwnership κ) ::
        .hasty v.toExpr integerOwnership :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_deref_shr_int_extract E L C T rest κ alive
    p x e closed extract

/-- The fractured heap vector and delayed ownership form a persistent sharing predicate. -/
theorem fracturedShared_persistent (layout : FracturedCopyLayout GF) (κ : Lft)
    (tid : NaInvPoolName) (l : Location) :
    Persistent (fracturedShared layout.own κ tid l) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fracturedShared_persistent layout κ tid l

/-- Shorten the lifetime of the fractured sharing while keeping the same owned vector. -/
theorem copy_layout_shr_mono (layout : FracturedCopyLayout GF) (κ κ' : Lft)
    (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ fracturedShared layout.own κ tid l -∗
      fracturedShared layout.own κ' tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.copy_layout_shr_mono layout κ κ' tid l

/-- The live-token sharing law for a fractured Copy layout. The original
points-to vector supplies the storage, and the owner payload can be recovered
through the original borrow's death recovery. -/
theorem copy_layout_share (layout : FracturedCopyLayout GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l layout.own tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ fracturedShared layout.own κ tid l ∗ lft_tok G.atomicName q κ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.copy_layout_share layout κ tid l q E hE

/-- A shared reference into a fractured Copy layout has persistent ownership. -/
theorem shrCopyOwnership_persistent (layout : FracturedCopyLayout GF) (κ : Lft)
    (tid : NaInvPoolName) (vs : List Value) : Persistent (shrCopyOwnership κ layout.own tid vs) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.shrCopyOwnership_persistent layout κ tid vs

/-- The shared reference itself occupies one cell for any pointee layout. -/
theorem shr_copy_ownership_has_size (own : Ownership GF) (κ : Lft) :
    OwnershipHasSize (shrCopyOwnership κ own) 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.shr_copy_ownership_has_size own κ

/-- Derive frozen [`copy_shr_acc`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L392-402)
for fractured layouts. Reserve the layout footprint from the pool and retain
a matching heap fraction to verify the returned vector. Closing rejoins the
pool and returns the exact lifetime token at the original mask. -/
theorem copy_layout_shr_acc (layout : FracturedCopyLayout GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E F : CoPset) (hE : ↑lftN ∪ ↑shrN ⊆ E)
    (hF : shrLocsE l (layout.size + 1) ⊆ F) :
    ⊢ lftCtx -∗ fracturedShared layout.own κ tid l -∗ NonAtomicInvariant.own tid F -∗
      lft_tok G.atomicName q κ ={E}=∗
        ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l layout.size) ∗
          (▷ copyCellsAt layout.own l r tid) ∗
          (NonAtomicInvariant.own tid (F \ shrLocsE l layout.size) -∗
            (▷ copyCellsAt layout.own l r tid) ={E}=∗ NonAtomicInvariant.own tid F ∗
              lft_tok G.atomicName q κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.copy_layout_shr_acc layout κ tid l q E F hE hF

/-- Frozen [`read_shr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/shr_bor.v#L85-97)
for fractured Copy layouts of any fixed size. The same reference, pool
mask, and local lifetime fraction return when the heap loan closes. -/
theorem read_shr_copy (E : ExternalCtx) (L : LocalCtx) (κ : Lft) (layout : FracturedCopyLayout GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (shrCopyOwnership κ layout.own) layout.own (shrCopyOwnership κ layout.own) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.read_shr_copy E L κ layout alive

/-- Frozen [`type_deref_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L218-233)
for one-cell fractured Copy layouts. The CPS read takes a step before
the result uses the delayed pointee ownership. -/
theorem type_deref_shr_copy_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (layout : FracturedCopyLayout GF) (single : layout.size = 1)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (shrCopyOwnership κ layout.own)]
      (.read .na1 p) (fun v => [.hasty p (shrCopyOwnership κ layout.own), .hasty v.toExpr layout.own]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_deref_shr_copy_path_instr E L κ layout single alive p

/-- Frozen [`type_deref`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L235-242)
for one-cell fractured Copy layouts. Keep the reference at its original
path and pass the result and residual entries to the substituted body. -/
theorem type_deref_shr_copy_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (layout : FracturedCopyLayout GF)
    (single : layout.size = 1) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrCopyOwnership κ layout.own) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (shrCopyOwnership κ layout.own) ::
        .hasty v.toExpr layout.own :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_deref_shr_copy_extract E L C T rest κ layout single alive p x e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
