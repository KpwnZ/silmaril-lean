module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCase

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_case_shr'`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L110-132).
The selected branch can take either its shared payload or the original sum. -/
theorem type_case_shr' (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (sharedRef κ ty).own :: T) e) ∨
      (⊢ typedBody E L C (.hasty p (sharedRef κ (packedSum types)).own :: T) e)) types branches) :
    ⊢ typedBody E L C (.hasty p (sharedRef κ (packedSum types)).own :: T)
      (.case (.read .na1 p) branches) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_case_shr' E L C T p κ types branches alive checked

/-- Frozen [`type_case_shr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L134-142).
Retain the original type context and prepend the selected shared payload view. -/
theorem type_case_shr (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (mem : .hasty p (sharedRef κ (packedSum types)).own ∈ T)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      ⊢ typedBody E L C (.hasty (sumPayloadPath p) (sharedRef κ ty).own :: T) e) types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_case_shr E L C T p κ types branches mem alive checked

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
