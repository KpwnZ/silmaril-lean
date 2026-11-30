module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCaseUnique

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_case_uniq'`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L57-99).
A branch can receive the unique payload at offset one. The original tag and padding
then go into the reconstruction obligation for the original borrow. -/
theorem type_case_uniq' (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (uniqOwnership κ ty.own) :: T) e) ∨
      (⊢ typedBody E L C (.hasty p (uniqOwnership κ (packedSum types).own) :: T) e)) types branches) :
    ⊢ typedBody E L C (.hasty p (uniqOwnership κ (packedSum types).own) :: T)
      (.case (.read .na1 p) branches) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_case_uniq' E L C T p κ types branches alive checked

/-- Frozen [`type_case_uniq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L101-108)
with hasty extraction from the input context. -/
theorem type_case_uniq (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T T' : TypeCtx GF)
    (p : Expr) (κ : Lft) (types : List (PackedType GF)) (branches : List Expr)
    (take : TypeCtxExtractHasty E L p (uniqOwnership κ (packedSum types).own) T T')
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (.hasty (sumPayloadPath p) (uniqOwnership κ ty.own) :: T') e) ∨
      (⊢ typedBody E L C (.hasty p (uniqOwnership κ (packedSum types).own) :: T') e)) types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_case_uniq E L C T T' p κ types branches take alive checked

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
