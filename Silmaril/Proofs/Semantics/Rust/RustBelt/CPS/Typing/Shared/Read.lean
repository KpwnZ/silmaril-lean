module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Integer
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyLayout
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.CopyRead

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem shrIntOwnership_persistent (κ : Lft) (tid : NaInvPoolName) (vs : List Value) :
    Persistent (shrIntOwnership (GF := GF) κ tid vs) :=
  shrCopyOwnership_persistent integerCopyLayout κ tid vs

theorem shr_int_ownership_has_size (κ : Lft) :
    OwnershipHasSize (shrIntOwnership (GF := GF) κ) 1 :=
  shr_copy_ownership_has_size integerOwnership κ

theorem read_shr_int (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    ⊢ typedRead E L (shrIntOwnership κ) integerOwnership (shrIntOwnership κ) :=
  read_shr_copy E L κ integerCopyLayout alive

theorem type_deref_shr_int_path_instr (E : ExternalCtx) (L : LocalCtx) (κ : Lft)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (p : Expr) :
    ⊢ typedInstruction E L [.hasty p (shrIntOwnership κ)]
      (.read .na1 p) (fun v => [.hasty p (shrIntOwnership κ), .hasty v.toExpr integerOwnership]) :=
  type_deref_shr_copy_path_instr E L κ integerCopyLayout rfl alive p

theorem type_deref_shr_int_extract (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (κ : Lft) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (p : Expr) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrIntOwnership κ) T rest) :
    (∀ v : Value, typedBody E L C (.hasty p (shrIntOwnership κ) ::
        .hasty v.toExpr integerOwnership :: rest) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  type_deref_shr_copy_extract E L C T rest κ integerCopyLayout rfl alive p x e closed extract

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
