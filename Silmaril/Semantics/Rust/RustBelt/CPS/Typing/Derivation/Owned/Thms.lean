module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Adequacy.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.BI Iris.ProgramLogic

/-- Every derived body is closed under its declared CPS variable scope. -/
theorem body_closed {ret scope T e} (derivation : Body ret scope T e) : e.Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_closed derivation

section
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Lower the syntactic case parts to the existing semantic tag, payload,
and padding context at the corresponding closed CPS paths. -/
theorem case_parts_interp (env : Environment) (p : Expr) (n : Nat)
    (variants : List Layout) (payload : Layout) (rest : Context) :
    Context.interp (GF := GF) env (caseParts p n variants payload ++ rest) =
      ownedSumParts (env.close p) n (interpVariants variants) payload.interp (Context.interp env rest) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.case_parts_interp env p n variants payload rest

/-- Theorem 7.1 for the owned derivation fragment. Interpret the exact variable
scope and linear context in the existing CPS body judgment. -/
theorem body_typed {ret scope T e} (derivation : Body ret scope T e) (E : ExternalCtx) (L : LocalCtx)
    (k : Value) (env : Environment) (names : env.names.Perm scope)
    (retValue : env.close (.var ret) = k.toExpr) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L [returnEntry L k] (Context.interp (GF := GF) env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.body_typed derivation E L k env
    names retValue pathsBound

end

/-- The closed nullary CPS function with its unary return parameter. -/
def mainValue {ret : String} {e : Expr} (derivation : Body ret [ret] [] e) : Value :=
  .recursive .anon [.named ret] e (body_closed derivation)

/-- A derivation with only the return binder and an empty input context
inhabits the frozen main type. -/
theorem main_typed {GF : BundledGFunctors} [TypeG GF] {ret : String} {e : Expr}
    (derivation : Body ret [ret] [] e) : TypedVal (GF := GF) (mainValue derivation) mainType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.main_typed derivation

/-- Theorem 7.2 for any syntactically derived closed main in the fragment. -/
theorem main_sound {ret : String} {e : Expr} (derivation : Body ret [ret] [] e)
    {reached : Config} (reach : Reaches ([entry (mainValue derivation)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  typed_val_soundness_closed (fun [inst : TypeG typeSigma] => @main_typed typeSigma inst _ _ derivation) reach

/-- Closed adequacy with the frozen trivial postcondition. -/
theorem main_adequate {ret : String} {e : Expr} (derivation : Body ret [ret] [] e) :
    adequate .NotStuck (entry (mainValue derivation)) Heap.empty (fun _ _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun t σ thread _ reach mem =>
    (main_sound derivation (reached := (t, σ)) reach).2 thread mem⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
