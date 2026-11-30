module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Share

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`borrow.v:tctx_share`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L26-35).
Share the registered pointee at the same path and lifetime. The packed
sharing law returns the lent token, which restores the local context at its
original fraction in the full-mask inclusion. -/
theorem tctx_share (E : ExternalCtx) (L : LocalCtx) (p : Expr) (κ : Lft)
    (ty : PackedType GF) (alive : LocalLifetimeAlive (GF := GF) E L κ) :
    TypeCtxIncl E L [.hasty p (uniqOwnership κ ty.own)] [.hasty p (sharedRef κ ty).own] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_share E L p κ ty alive

/-- Frozen [`borrow.v:tctx_extract_hasty_share_samelft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L57-65).
Use full packed subtyping on the extracted shared copy. The retained shared
entry has the original pointee type, and the tail is preserved. -/
theorem tctx_extract_hasty_share_samelft (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ty ty' : PackedType GF) (κ : Lft) (T : TypeCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (sharedRef κ ty).own
      (.hasty p (uniqOwnership κ ty'.own) :: T) (.hasty p (sharedRef κ ty').own :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_extract_hasty_share_samelft
    E L p ty ty' κ T alive sub

/-- Frozen [`borrow.v:tctx_extract_hasty_share`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/borrow.v#L46-55).
Reborrow at the requested lifetime before sharing. The original unique
reference is blocked by that lifetime and can be recovered at its death. -/
theorem tctx_extract_hasty_share (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ty ty' : PackedType GF) (κ κ' : Lft) (T : TypeCtx GF)
    (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (incl : LocalLifetimeIncl (GF := GF) E L κ κ') (sub : subtype E L ty' ty) :
    TypeCtxExtractHasty E L p (sharedRef κ ty).own
      (.hasty p (uniqOwnership κ' ty'.own) :: T)
      (.hasty p (sharedRef κ ty').own :: .blocked p κ (uniqOwnership κ' ty'.own) :: T) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.tctx_extract_hasty_share E L p ty ty' κ κ' T alive incl sub

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
