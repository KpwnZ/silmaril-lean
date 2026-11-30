module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem end_two_integer_borrows (κ unrelated : Lft) (different : unrelated ≠ κ)
    (parents : List Lft) (L : LocalCtx) (live left held right k : Value) (frameOwn : Ownership GF) :
    let own := boxOwnership 1 integerOwnership
    let frame := TypeCtxEntry.hasty live.toExpr frameOwn
    let heldEntry := TypeCtxEntry.blocked held.toExpr unrelated own
    let ret : ContCtxEntry GF := ⟨k, L, 2, fun args =>
      [frame, .hasty args[0].toExpr own, heldEntry, .hasty args[1].toExpr own]⟩
    (⊢ typedBody [] ((κ, parents) :: L) [ret] [frame, .hasty left.toExpr own, heldEntry, .hasty right.toExpr own]
      (.letIn .anon endLifetimeExpr (.app k.toExpr [left.toExpr, right.toExpr]))) := by
  let own := boxOwnership 1 (integerOwnership (GF := GF))
  let frame := TypeCtxEntry.hasty live.toExpr frameOwn
  let heldEntry := TypeCtxEntry.blocked held.toExpr unrelated own
  let ret : ContCtxEntry GF := ⟨k, L, 2, fun args =>
    [frame, .hasty args[0].toExpr own, heldEntry, .hasty args[1].toExpr own]⟩
  let input := [frame, .hasty left.toExpr own, heldEntry, .hasty right.toExpr own]
  let blocked := [frame, .blocked left.toExpr κ own, heldEntry, .blocked right.toExpr κ own]
  let scopedL := (κ, parents) :: L
  let jump := Expr.app k.toExpr [left.toExpr, right.toExpr]
  change ⊢ typedBody [] scopedL [ret] input (.letIn .anon endLifetimeExpr jump)
  have borrow : TypeCtxIncl [] scopedL input blocked := by
    intro tid qL
    have borrowLeft := Borrow.tctx_borrow (GF := GF) [] scopedL left.toExpr 1 1 integerOwnership κ tid qL
    have borrowRight := Borrow.tctx_borrow (GF := GF) [] scopedL right.toExpr 1 1 integerOwnership κ tid qL
    rw [Borrow.own_ptr_box] at borrowLeft borrowRight
    simp only [input, blocked, typeCtx] at borrowLeft borrowRight ⊢
    iintro #HLft #HE HL ⟨Hframe, Hleft, Hheld, Hright, _⟩
    imod borrowLeft $$ HLft HE HL [Hleft] with ⟨HL, Hleft⟩
    · iframe Hleft
    icases Hleft with ⟨_, Hleft, _⟩
    imod borrowRight $$ HLft HE HL [Hright] with ⟨HL, Hright⟩
    · iframe Hright
    icases Hright with ⟨_, Hright, _⟩
    imodintro
    iframe HL Hframe Hleft Hheld Hright
  have keyDifferent : intersectionKey unrelated ≠ intersectionKey κ := by
    intro eq
    apply different
    simpa only [intersectionKey_spec] using congrArg Iris.Std.ListPerm.ofList eq
  have unblock : UnblockTctx κ blocked input := by
    simpa only [input, blocked, frame, heldEntry, unblockEntries, ite_true, ite_eq_right keyDifferent] using
      unblock_tctx_entries κ blocked
  have closed : jump.Closed [] := by
    simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, left.closed, right.closed]
  iapply typed_body_tctx_incl [] scopedL [ret] borrow _
  iapply type_endlft [] L [ret] blocked input κ parents jump closed unblock
  exact typed_body_jump [] [ret] ret #v[left, right] List.mem_cons_self

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
