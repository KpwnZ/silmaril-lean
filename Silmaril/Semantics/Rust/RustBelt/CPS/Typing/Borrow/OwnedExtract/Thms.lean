module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.OwnedExtract

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- The ownership arm of frozen
[`own.v:own_type_incl`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L93-116)
at a fixed allocation size parameter. Full pointee subtyping supplies the
size equality and the delayed conversion of the owned values. The exact
freeability assertion stays with the same location and cell vector. -/
theorem own_mono_ownership (E : ExternalCtx) (L : LocalCtx) (n : Nat)
    (source target : PackedType GF) (sub : subtype E L source target) :
    OwnershipSubtype E L (ownPtrOwnership n source.size source.own)
      (ownPtrOwnership n target.size target.own) 1 1 :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.own_mono_ownership E L n source target sub

/-- Frozen [`borrow.v:tctx_extract_hasty_borrow`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L67-74).
Convert the owning pointer before borrowing. The blocked owner therefore
recovers at the target pointee type. -/
theorem tctx_extract_hasty_borrow (E : ExternalCtx) (L : LocalCtx) (p : Expr) (n : Nat)
    (ty ty' : PackedType GF) (κ : Lft) (T : TypeCtx GF) (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (uniqOwnership κ ty.own)
      (.hasty p (ownPtrOwnership n ty'.size ty'.own) :: T)
      (.blocked p κ (ownPtrOwnership n ty.size ty.own) :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_extract_hasty_borrow E L p n ty ty' κ T sub

/-- Frozen [`borrow.v:tctx_extract_hasty_borrow_share`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L76-84).
Borrow and share at the source type, then convert only the extracted shared
copy. Both the retained shared reference and the blocked owning pointer
keep the source type. -/
theorem tctx_extract_hasty_borrow_share (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ty ty' : PackedType GF) (κ : Lft) (n : Nat) (T : TypeCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (sharedRef κ ty).own
      (.hasty p (ownPtrOwnership n ty'.size ty'.own) :: T)
      (.hasty p (sharedRef κ ty').own :: .blocked p κ (ownPtrOwnership n ty'.size ty'.own) :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_extract_hasty_borrow_share E L p ty ty' κ n T alive sub

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
