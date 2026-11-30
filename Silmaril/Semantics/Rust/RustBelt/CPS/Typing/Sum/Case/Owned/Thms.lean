module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCaseOwned
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumCaseOwnedCleanup

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Packed Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_case_own'`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L11-45).
The actual tag selects a branch taking either the three linear parts or the reassembled sum. -/
theorem type_case_own' (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T : TypeCtx GF)
    (p : Expr) (n : Nat) (types : List (PackedType GF)) (branches : List Expr)
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (ownedSumParts p n types ty T) e) ∨
      (⊢ typedBody E L C (.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own) :: T) e))
      types branches) :
    ⊢ typedBody E L C (.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own) :: T)
      (.case (.read .na1 p) branches) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_case_own' E L C T p n types branches checked

/-- Frozen [`type_case_own`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L47-55)
with hasty extraction from the input context. -/
theorem type_case_own (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (T T' : TypeCtx GF)
    (p : Expr) (n : Nat) (types : List (PackedType GF)) (branches : List Expr)
    (take : TypeCtxExtractHasty E L p (ownPtrOwnership n (packedSum types).size (packedSum types).own) T T')
    (checked : List.Forall₂ (fun ty e =>
      (⊢ typedBody E L C (ownedSumParts p n types ty T') e) ∨
      (⊢ typedBody E L C (.hasty p (ownPtrOwnership n (packedSum types).size (packedSum types).own) :: T') e))
      types branches) :
    ⊢ typedBody E L C T (.case (.read .na1 p) branches) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_case_own E L C T T' p n types branches take checked

/-- Rejoin all three owned case parts for deletion, using the inverse of
the frozen freeability and heap-vector splits. The reconstructed owner
has the same allocation denominator and uninitialized contents. -/
theorem owned_sum_parts_rejoin_uninit (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (types : List (PackedType GF)) (payload : PackedType GF) (fit : payload.size ≤ sumPayloadSize types)
    (rest : TypeCtx GF) :
    TypeCtxIncl E L (ownedSumParts p n types payload rest)
      (.hasty p (ownPtrOwnership n (packedSum types).size (uninitOwnership (packedSum types).size)) :: rest) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.owned_sum_parts_rejoin_uninit E L p n types payload fit rest

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
