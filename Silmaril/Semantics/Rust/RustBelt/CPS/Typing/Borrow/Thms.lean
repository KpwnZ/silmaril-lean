module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Context
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Freeability
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Nested
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Reborrow

/-!
Frozen [`tctx_borrow`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L15-24)
(SHA-256 `ccb48ed2fe9afdac94a34a0d52aaae0b821690ce32be3c69d82e3f5413e0f41f`)
and the blocked-head case of
[`type_context.v:291–304`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L291-304)
(SHA-256 `6b460831ab51b183ab61862e9842276015ee5c2cb2927d5fe15336f57237158b`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`freeable_sz_split`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L34-44).
Each subrange carries its own size divided by the original allocation size. -/
theorem freeable_sz_split (n a b : Nat) (l : Operational.Location) :
    freeableSize (GF := GF) n (a + b) l ⊣⊢
      freeableSize n a l ∗ freeableSize n b (l.shift a) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.freeable_sz_split n a b l

/-- The source's `box` specialization `own_ptr size ty`. -/
theorem own_ptr_box (size : Nat) (own : Ownership GF) :
    ownPtrOwnership size size own = boxOwnership size own :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.own_ptr_box size own

/-- Use the blocked head's death wand and preserve the rest of the type context.
This is `unblock_tctx_cons_unblock` with the tail left intact. -/
theorem unblock_tctx_head (tid : NaInvPoolName) (p : Expr) (κ : Lft)
    (own : Ownership GF) (T : TypeCtx GF) :
    ⊢ lft_dead G.atomicName κ -∗ typeCtx tid (.blocked p κ own :: T) ={⊤}=∗
      typeCtx tid (.hasty p own :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.unblock_tctx_head tid p κ own T

/-- Borrow the pointee of an owned pointer at the same path. Its freeability
stays with the blocked owner, whose death wand recovers the borrowed cells.
The external and local lifetime contexts may be arbitrary. -/
theorem tctx_borrow (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n size : Nat)
    (own : Ownership GF) (κ : Lft) :
    TypeCtxIncl E L [.hasty p (ownPtrOwnership n size own)]
      [.hasty p (uniqOwnership κ own), .blocked p κ (ownPtrOwnership n size own)] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_borrow E L p n size own κ

/-- The ownership projection of
[`uniq_bor.v:tctx_reborrow_uniq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L112-121).
The blocked reference recovers the original borrow upon the shorter lifetime's death. -/
theorem tctx_reborrow_uniq (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (κ κ' : Lft) (incl : LocalLifetimeIncl (GF := GF) E L κ' κ) :
    TypeCtxIncl E L [.hasty p (uniqOwnership κ own)]
      [.hasty p (uniqOwnership κ' own), .blocked p κ' (uniqOwnership κ own)] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_reborrow_uniq E L p own κ κ' incl

/-- Frozen `type_deref_uniq_uniq_instr` (`typing/borrow.v:142–164`).
The non-atomic load provides the step for unnesting. Closing the outer
pointer cell returns the lifetime fraction to the local context. -/
theorem type_deref_uniq_uniq_instr (E : ExternalCtx) (L : LocalCtx) (κ κ' : Lft)
    (p : Expr) (own : Ownership GF) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (incl : LocalLifetimeIncl (GF := GF) E L κ κ') :
    ⊢ typedInstruction E L [.hasty p (uniqOwnership κ (uniqOwnership κ' own))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (uniqOwnership κ own)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.type_deref_uniq_uniq_instr E L κ κ' p own alive incl

/-- Frozen `type_deref_uniq_uniq` (`typing/borrow.v:166–172`). The extracted
outer reference is consumed and the context tail goes to the continuation. -/
theorem type_deref_uniq_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ κ' : Lft) (p : Expr) (own : Ownership GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (incl : LocalLifetimeIncl (GF := GF) E L κ κ')
    (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (uniqOwnership κ (uniqOwnership κ' own)) T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr (uniqOwnership κ own) :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.type_deref_uniq_uniq
    E L C T rest κ κ' p own alive incl x e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
