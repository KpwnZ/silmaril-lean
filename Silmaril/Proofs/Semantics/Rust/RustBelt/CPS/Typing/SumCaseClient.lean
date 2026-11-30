module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Client.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared.Variance
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem literal_branch (κ : Lft) (p : Expr) (k : Value) (n : Int)
    (frame sumRef : TypeCtxEntry GF) (C : ContCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) [] [(κ, [])] κ)
    (mem : (⟨k, [(κ, [])], 1, fun args =>
      [.hasty args[0].toExpr (literalIntegerType n).own, frame, sumRef]⟩ : ContCtxEntry GF) ∈ C) :
    ⊢ typedBody [] [(κ, [])] C
      [.hasty (sumPayloadPath p) (sharedRef κ (literalIntegerType n)).own, frame, sumRef]
      (taggedLiteralBranch p k) := by
  let L : LocalCtx := [(κ, [])]
  let layout := refinedIntegerLayout (GF := GF) (fun z => z = n)
  let path := sumPayloadPath p
  let own := shrCopyOwnership κ layout.own
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun args =>
    [.hasty args[0].toExpr layout.own, frame, sumRef]⟩
  let jump := Expr.app k.toExpr [.var "payload"]
  have refShape : (sharedRef κ (literalIntegerType (GF := GF) n)).own = own := rfl
  rw [refShape]
  change ⊢ typedBody [] L C [.hasty path own, frame, sumRef]
    (.letIn (.named "payload") (.read .na1 path) jump)
  have closed : jump.Closed ["payload"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["payload"]) (by simp)
    simpa [jump, Expr.Closed, Expr.isClosed, Expr.areClosed] using kClosed
  have take := tctx_extract_hasty_here_eq [] L path path own [frame, sumRef] rfl
  iapply type_deref_shr_copy_extract [] L C _ [frame, sumRef] κ layout rfl alive path
    (.named "payload") jump closed take
  iintro %v
  have fixed : k.toExpr.subst "payload" v.toExpr = k.toExpr :=
    subst_eq_self_of_closed _ "payload" v.toExpr k.closed (by simp)
  have bind : Expr.substBinder (.named "payload") v.toExpr jump = .app k.toExpr [v.toExpr] := by
    simp [jump, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bind]
  let arg : TypeCtxEntry GF := .hasty v.toExpr layout.own
  have preserve : TypeCtxIncl [] L [.hasty path own, arg, frame, sumRef] [arg, frame, sumRef] := by
    intro tid q
    simp only [typeCtx]
    iintro _ _ HL ⟨_, Hvalue, Hframe, Hsum, _⟩
    imodintro
    iframe HL Hvalue Hframe Hsum
  iapply typed_body_tctx_incl [] L C preserve (.app k.toExpr [v.toExpr])
  exact typed_body_jump [] C ret #v[v] mem

theorem share_and_case_tagged_literals (κ : Lft) (p : Expr) (k₀ k₁ : Value)
    (frame : TypeCtxEntry GF) :
    let sum := literalPairSum (GF := GF)
    let retained := TypeCtxEntry.hasty p (sharedRef κ sum).own
    let ret₀ : ContCtxEntry GF := ⟨k₀, [(κ, [])], 1, fun args =>
      [.hasty args[0].toExpr (literalIntegerType 7).own, frame, retained]⟩
    let ret₁ : ContCtxEntry GF := ⟨k₁, [(κ, [])], 1, fun args =>
      [.hasty args[0].toExpr (literalIntegerType 11).own, frame, retained]⟩
    (⊢ typedBody [] [(κ, [])] [ret₀, ret₁]
      [frame, .hasty p (uniqOwnership κ sum.own)] (taggedLiteralCase p k₀ k₁)) := by
  let L : LocalCtx := [(κ, [])]
  let types : List (PackedType GF) := [literalIntegerType 7, literalIntegerType 11]
  let sum := packedSum types
  let retained : TypeCtxEntry GF := .hasty p (sharedRef κ sum).own
  let ret₀ : ContCtxEntry GF := ⟨k₀, L, 1, fun args =>
    [.hasty args[0].toExpr (literalIntegerType 7).own, frame, retained]⟩
  let ret₁ : ContCtxEntry GF := ⟨k₁, L, 1, fun args =>
    [.hasty args[0].toExpr (literalIntegerType 11).own, frame, retained]⟩
  let C := [ret₀, ret₁]
  let T := [frame, retained]
  let input := [frame, .hasty p (uniqOwnership κ sum.own)]
  have alive : LocalLifetimeAlive (GF := GF) [] L κ :=
    lctx_lft_alive_local [] L κ [] (by simp [L]) (by simp)
  have share : TypeCtxIncl [] L input T := by
    intro tid q
    have convert := Borrow.tctx_share [] L p κ sum alive tid q
    simp only [input, T, typeCtx] at convert ⊢
    iintro #HLft #HE HL ⟨Hframe, Hinput, _⟩
    imod convert $$ HLft HE HL [Hinput] with ⟨HL, Hsum, _⟩
    · iframe Hinput
    imodintro
    iframe HL Hframe Hsum
  have branches : List.Forall₂ (fun ty e =>
      ⊢ typedBody [] L C (.hasty (sumPayloadPath p) (sharedRef κ ty).own :: T) e)
      types [taggedLiteralBranch p k₀, taggedLiteralBranch p k₁] :=
    .cons (literal_branch κ p k₀ 7 frame retained C alive List.mem_cons_self)
      (.cons (literal_branch κ p k₁ 11 frame retained C alive (List.mem_cons_of_mem _ List.mem_cons_self)) .nil)
  exact (type_case_shr [] L C T p κ types _ (List.mem_cons_of_mem _ List.mem_cons_self) alive branches).trans
    (typed_body_tctx_incl [] L C share (taggedLiteralCase p k₀ k₁))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
