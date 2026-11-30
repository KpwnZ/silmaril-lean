module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Lifetime
open Operational (Location)
open Packed (boolPacked)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The child frees a full boxed Boolean. The parent calls its continuation
with a separate boxed Boolean and its original local lifetime. -/
theorem fork_box_bool_then_return (E : ExternalCtx) (κ : Lft) (k : Value)
    (childLoc parentLoc : Location) :
    let childArg : Value := .lit (.loc childLoc)
    let parentArg : Value := .lit (.loc parentLoc)
    let boolBox := boxOwnership 1 (boolPacked (GF := GF)).own
    (⊢ typedBody E [(κ, [])] [returnCont κ k boolBox]
      [.hasty childArg.toExpr boolBox, .hasty parentArg.toExpr boolBox]
      (.letIn .anon (.fork (deleteExpr 1 childArg.toExpr)) (.app k.toExpr [parentArg.toExpr]))) := by
  dsimp only
  let childArg : Value := .lit (.loc childLoc)
  let parentArg : Value := .lit (.loc parentLoc)
  let boolBox := boxOwnership 1 (boolPacked (GF := GF)).own
  let ret := returnCont κ k boolBox
  let input : TypeCtx GF := [.hasty childArg.toExpr boolBox]
  let rest : TypeCtx GF := [.hasty parentArg.toExpr boolBox]
  let child := deleteExpr 1 childArg.toExpr
  let tail := Expr.app k.toExpr [parentArg.toExpr]
  change ⊢ typedBody E [(κ, [])] [ret] (input ++ rest) (.letIn .anon (.fork child) tail)
  have sized : OwnershipHasSize (boolPacked (GF := GF)).own 1 := Packed.owned_size boolPacked
  have childTyped : ⊢ typedBody E [] [] input child := by
    iunfold typedBody
    iintro %tid #HLft #HE Hpool HL _ Hinput
    ihave Hdelete := type_delete_instr E [] 1 boolPacked.own sized childArg.toExpr
    iunfold typedInstruction at Hdelete
    iapply wp_wand $$ (Hdelete $$ %tid HLft HE Hpool HL Hinput)
    iintro %_ _
    itrivial
  have send : Packed.Send (boolPacked (GF := GF)) := fun _ _ _ => .rfl
  have fork := type_fork_instr E [(κ, [])] [] childArg boolBox child
    (box_ownership_send 1 boolPacked.own send) childTyped
  let args : Vector Value ret.arity := ⟨#[parentArg], rfl⟩
  have jump : ⊢ typedBody E [(κ, [])] [ret] rest tail :=
    typed_body_jump E [ret] ret args List.mem_cons_self
  have closed : tail.Closed [] := by
    change (k.toExpr.isClosed [] && true) = true
    simp only [show k.toExpr.isClosed [] = true from k.closed, Bool.and_self]
  have extract := tctx_extract_ctx_perm (GF := GF) E [(κ, [])]
    (input := input) (rest := rest) (List.Perm.refl (input ++ rest))
  exact jump.trans (type_seq E [(κ, [])] [ret] (input ++ rest) rest input []
    (.fork child) tail closed fork extract)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
