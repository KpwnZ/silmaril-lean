module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Soundness
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SemanticValue

/-!
Frozen [`soundness.v`, lines 11–70](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L11-70)
(SHA-256 `cb77d69baed0df2078d8a5cc00ede727c7f2109c4f4a0d09fbf26233ec471940`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors}
local bi (IProp GF)

/-- Install the recursive lifetime context and allocate the initial thread's
non-atomic invariant token in an existing heap and invariant model. -/
theorem type_init [LRustG GF] [TypeResources GF] (E : CoPset) :
    ⊢ |={E}=> ∃ γa γ,
      letI : TypeG GF := TypeG.withLifetimes γa γ
      iprop(lftCtx ∗ ∃ tid, NonAtomicInvariant.own tid ⊤) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_init E

/-- A closed unary recursive application takes a β-step before requiring its
substituted body's WP. -/
theorem wp_rec_one [LRustG GF] (self param : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, param])) (arg : Value) (post : Value → IProp GF) :
    (▷ WP (unaryBody self param body arg) {{ post }}) ⊢
      WP (Expr.app (Value.recursive self [param] body closed).toExpr [arg.toExpr]) {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.wp_rec_one self param body closed arg post

/-- The actual unary exit lambda inhabits the continuation context for `main_type`. -/
theorem exit_cont [TypeG GF] (κ : Lft) (tid : NaInvPoolName) :
    ⊢ mainCont (GF := GF) κ exitCont tid :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.exit_cont κ tid

/-- Eliminate semantic value typing at the program's entry call. -/
theorem typed_main_entry_wp [TypeG GF] {main : Value} (typed : TypedMain (GF := GF) main)
    (tid : NaInvPoolName) :
    lftCtx ∗ NonAtomicInvariant.own tid ⊤ ⊢ WP (entry main) {{ _v, ⌜True⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_main_entry_wp typed tid

/-- General preG form of the direct soundness theorem for the restricted main type,
using the operational adequacy and race theorems for CPS λRust. -/
theorem type_soundness [TypePreG GF] {main : Value}
    (typed : ∀ [TypeG GF], TypedMain (GF := GF) main)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_soundness typed reach

/-- Soundness when the program uses only the ghost functors of `typeSigma`. -/
theorem type_soundness_closed {main : Value}
    (typed : ∀ [TypeG typeSigma], TypedMain (GF := typeSigma) main)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  type_soundness typed reach

section
variable [TypeG GF]

/-- Ownership of an already evaluated path in a singleton type context. -/
theorem type_ctx_value (tid : NaInvPoolName) (v : Value) (own : Ownership GF) :
    typeCtx tid [.hasty v.toExpr own] ⊣⊢ own tid [v] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_ctx_value tid v own

/-- Unit owns no cells or freeability. A boxed unit still has to be a location. -/
theorem box_unit_ownership (tid : NaInvPoolName) (v : Value) :
    boxOwnership 0 unitOwnership tid [v] ⊣⊢ boxUnitOwn v :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.box_unit_ownership tid v

/-- Specialize the source-shaped semantic value judgment to the entry interface. -/
theorem typed_val_main {main : Value} (typed : TypedVal (GF := GF) main mainType) :
    TypedMain (GF := GF) main :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_val_main typed

/-- The already evaluated, reflexive type-context instance of
[`cont.v:type_jump`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L11-26). -/
theorem typed_body_jump (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (args : Vector Value x.arity) (mem : x ∈ C) :
    ⊢ typedBody E x.lifetimes C (x.inputs args)
      (Expr.app x.continuation.toExpr (args.toList.map Value.toExpr)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_body_jump E C x args mem

/-- Introduce nullary function ownership from its boxed body contract.
With an anonymous self binder this covers the closed, capture-free nullary case
of [`function.v:type_fn`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L424-439). -/
theorem typed_val_nullary {A : Type} (E : A → Lft → ExternalCtx) (size : A → Nat)
    (own : A → Ownership GF) (self ret : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, ret]))
    (typed : ∀ (x : A) (κ : Lft) (k : Value),
      ⊢ typedBody (E x κ) [(κ, [])] [returnCont κ k (boxOwnership (size x) (own x))]
        [] (unaryBody self ret body k)) :
    TypedVal (.recursive self [ret] body closed) (nullaryFnOwnership E size own) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.typed_val_nullary E size own self ret body closed typed

end

/-- Theorem 7.2 at the semantic main premise. A derivation using Theorem 7.1's
general typing rules would establish the premise separately. -/
theorem typed_val_soundness [TypePreG GF] {main : Value}
    (typed : ∀ [TypeG GF], TypedVal (GF := GF) main mainType)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  type_soundness (fun [inst : TypeG GF] => typed_val_main (typed := @typed inst)) reach

/-- Theorem 7.2 with the closed ghost functor bundle. -/
theorem typed_val_soundness_closed {main : Value}
    (typed : ∀ [TypeG typeSigma], TypedVal (GF := typeSigma) main mainType)
    {reached : Config} (reach : Reaches ([entry main], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  typed_val_soundness typed reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
