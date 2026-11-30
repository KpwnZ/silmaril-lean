module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow CPS.Typing.Shared.Variance
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem case_owned_uneven (L : LocalCtx) (p : Expr) (split done : Value)
    (frame : TypeCtxEntry GF) :
    let types := unevenOwnedVariants (GF := GF)
    let onSplit : ContCtxEntry GF :=
      ⟨split, L, 0, fun _ => ownedSumParts p 3 types (literalIntegerType 7) [frame]⟩
    let onDone : ContCtxEntry GF := ⟨done, L, 0, fun _ => [frame]⟩
    (⊢ typedBody [] L [onSplit, onDone]
      [frame, .hasty p (ownPtrOwnership 3 3 (packedSum types).own)]
      (ownedSumCaseClient p split done)) := by
  let types := unevenOwnedVariants (GF := GF)
  let onSplit : ContCtxEntry GF :=
    ⟨split, L, 0, fun _ => ownedSumParts p 3 types (literalIntegerType 7) [frame]⟩
  let onDone : ContCtxEntry GF := ⟨done, L, 0, fun _ => [frame]⟩
  let C := [onSplit, onDone]
  let own := (packedSum types).own
  let short := Expr.app split.toExpr []
  let jump := Expr.app done.toExpr []
  let wide := Expr.letIn .anon (deleteExpr 3 p) jump
  have size : (packedSum types).size = 3 := rfl
  have sized : OwnershipHasSize own 3 := (packedSum types).property.2.1
  have jumpClosed : jump.Closed [] := by
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using done.closed
  have shortTyped : ⊢ typedBody [] L C (ownedSumParts p 3 types (literalIntegerType 7) [frame]) short :=
    typed_body_jump [] C onSplit #v[] List.mem_cons_self
  have wideTyped : ⊢ typedBody [] L C [.hasty p (ownPtrOwnership 3 3 own), frame] wide := by
    rw [own_ptr_box]
    iapply type_delete [] L C _ [frame] 3 own sized p jump jumpClosed (List.Perm.refl _)
    exact typed_body_jump [] C onDone #v[] (List.mem_cons_of_mem _ List.mem_cons_self)
  have take : TypeCtxExtractHasty [] L p (ownPtrOwnership 3 (packedSum types).size own)
      [frame, .hasty p (ownPtrOwnership 3 3 own)] [frame] := by
    rw [size]
    exact tctx_extract_hasty_further [] L p _ frame (tctx_extract_hasty_here_eq [] L p p _ [] rfl)
  apply type_case_own [] L C _ [frame] p 3 types [short, wide] take
  exact .cons (Or.inl shortTyped) (.cons (Or.inr wideTyped) .nil)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
