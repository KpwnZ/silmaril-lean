module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Packed Borrow

variable {GF : BundledGFunctors} [TypeG GF]

/-- The frozen location offset on a hasty path. -/
def productOffsetPath (p : Expr) (off : Nat) : Expr :=
  .binOp .offset p (.lit (.int off))

/-- Frozen `hasty_ptr_offsets`. Each place advances by the preceding component's width. -/
noncomputable def hastyPtrOffsets (p : Expr) (ptr : PackedType GF → Ownership GF) :
    List (PackedType GF) → Nat → TypeCtx GF
  | [], _ => []
  | ty :: types, off => .hasty (productOffsetPath p off) (ptr ty) ::
      hastyPtrOffsets p ptr types (off + ty.size)

/-- Frozen `extract_tyl`. Extract components in layout order while threading the residual context. -/
def ExtractProductComponents (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) :
    List (PackedType GF) → Nat → TypeCtx GF → TypeCtx GF → Prop
  | [], _, T, rest => T = rest
  | ty :: types, off, T, rest =>
      ∃ middle, TypeCtxExtractHasty E L (productOffsetPath p off) (ptr ty) T middle ∧
        ExtractProductComponents E L p ptr types (off + ty.size) middle rest

/-- Apply the frozen owning-pointer constructor with one fixed allocation denominator. -/
noncomputable def ownProductPointer (n : Nat) (ty : PackedType GF) : Ownership GF :=
  ownPtrOwnership n ty.size ty.own

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
