module

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

-- The jump requires the evaluated copy, the untouched frame, and the
-- original path entry, all under the original local context.
private theorem letpath_retains_copy (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (own : Ownership GF) (copy : OwnershipCopy own) (frame : TypeCtxEntry GF) (k : Value) :
    let T := [frame, TypeCtxEntry.hasty p own]
    let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr own :: T⟩
    (⊢ typedBody E L [ret] T (Expr.letIn (.named "copy") p (.app k.toExpr [.var "copy"]))) := by
  let T := [frame, TypeCtxEntry.hasty p own]
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args => .hasty args[0].toExpr own :: T⟩
  let jump := Expr.app k.toExpr [.var "copy"]
  change ⊢ typedBody E L [ret] T (Expr.letIn (.named "copy") p jump)
  have kClosed := closed_weaken _ k.closed (larger := ["copy"]) (by simp)
  have closed : jump.Closed ["copy"] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using kClosed
  have extract : TypeCtxExtractHasty E L p own T T :=
    copy_elem_of_tctx_incl E L T p own copy (List.mem_cons_of_mem frame List.mem_cons_self)
  iapply type_letpath E L [ret] T T p own (.named "copy") jump closed extract
  iintro %v
  have bindCopy : Expr.substBinder (.named "copy") v.toExpr jump = .app k.toExpr [v.toExpr] := by
    have fixed := subst_eq_self_of_closed _ "copy" v.toExpr k.closed (by simp)
    simp [jump, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bindCopy]
  exact typed_body_jump E [ret] ret (Vector.singleton v) List.mem_cons_self

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
