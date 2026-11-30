module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.SumConstruction

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Frozen [`type_sum_unit_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L184-197).
Write the tag of a unit variant and preserve the rest of the allocation as padding. -/
theorem type_sum_unit_instr (E : ExternalCtx) (L : LocalCtx)
    (tag : Nat) (types : List (PackedType GF)) (dstIn dstOut : Ownership GF)
    (dst : Expr)
    (lookup : types[tag]? = some packedUnit)
    (write : ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut) :
    ⊢ typedInstruction E L [.hasty dst dstIn]
      (sumUnitExpr (tag : Int) dst) (fun _ => [.hasty dst dstOut]) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_sum_unit_instr E L tag types dstIn dstOut dst lookup write

/-- Frozen [`type_sum_unit`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L199-211).
Sequence unit injection with the retyped destination and the original context tail. -/
theorem type_sum_unit (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF)
    (tag : Int) (types : List (PackedType GF)) (dstIn dstOut : Ownership GF)
    (dst e : Expr)
    (closed : e.Closed []) (nonnegative : 0 ≤ tag) (sty : PackedType GF) (sumEq : sty = packedSum types)
    (extract : TypeCtxExtractHasty E L dst dstIn T rest)
    (lookup : types[tag.toNat]? = some packedUnit)
    (write : ⊢ typedWrite E L dstIn sty.size sty.own dstOut) :
    typedBody E L C (.hasty dst dstOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (sumUnitExpr tag dst) e) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_sum_unit E L C T rest tag types dstIn dstOut dst e closed nonnegative sty sumEq extract lookup write

/-- Frozen [`type_sum_assign_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L144-168).
Write the tag before evaluating the payload path. The selected packed ownership supplies the one-cell size law. -/
theorem type_sum_assign_instr (E : ExternalCtx) (L : LocalCtx)
    (tag : Nat) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut : Ownership GF)
    (dst src : Expr)
    (lookup : types[tag]? = some ty)
    (write : ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut) :
    ⊢ typedInstruction E L [.hasty dst dstIn, .hasty src ty.own]
      (sumAssignExpr (tag : Int) dst src) (fun _ => [.hasty dst dstOut]) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_sum_assign_instr E L tag types ty dstIn dstOut dst src lookup write

/-- Frozen [`type_sum_assign`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L170-182).
Sequence one-cell injection with the retyped destination and the original context tail. -/
theorem type_sum_assign (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF)
    (tag : Int) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut : Ownership GF)
    (dst src e : Expr)
    (closed : e.Closed []) (nonnegative : 0 ≤ tag) (sty : PackedType GF) (sumEq : sty = packedSum types)
    (extract : TypeCtxExtractCtx E L [.hasty dst dstIn, .hasty src ty.own] T rest)
    (lookup : types[tag.toNat]? = some ty)
    (write : ⊢ typedWrite E L dstIn sty.size sty.own dstOut) :
    typedBody E L C (.hasty dst dstOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (sumAssignExpr tag dst src) e) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_sum_assign E L C T rest tag types ty dstIn dstOut dst src e closed nonnegative sty sumEq extract lookup write

/-- Frozen [`type_sum_memcpy_instr`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L213-248).
Write the tag before opening the source loan. Copy only the selected payload width and preserve the destination padding. -/
theorem type_sum_memcpy_instr (E : ExternalCtx) (L : LocalCtx)
    (tag : Nat) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut srcIn srcOut : Ownership GF)
    (dst src : Expr)
    (lookup : types[tag]? = some ty)
    (write : ⊢ typedWrite E L dstIn (packedSum types).size (packedSum types).own dstOut)
    (read : ⊢ typedRead E L srcIn ty.own srcOut) :
    ⊢ typedInstruction E L [.hasty dst dstIn, .hasty src srcIn]
      (sumMemcpyExpr (tag : Int) (ty.size : Int) dst src) (fun _ => [.hasty dst dstOut, .hasty src srcOut]) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_sum_memcpy_instr E L tag types ty dstIn dstOut srcIn srcOut dst src lookup write read

/-- Frozen [`type_sum_memcpy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L250-264).
Sequence payload copy with both accessor outputs and the original context tail. -/
theorem type_sum_memcpy (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF)
    (tag : Int) (types : List (PackedType GF)) (ty : PackedType GF) (dstIn dstOut srcIn srcOut : Ownership GF)
    (dst src e : Expr) (size : Int)
    (closed : e.Closed []) (nonnegative : 0 ≤ tag) (sty : PackedType GF) (sumEq : sty = packedSum types)
    (extract : TypeCtxExtractCtx E L [.hasty dst dstIn, .hasty src srcIn] T rest)
    (lookup : types[tag.toNat]? = some ty)
    (write : ⊢ typedWrite E L dstIn sty.size sty.own dstOut)
    (read : ⊢ typedRead E L srcIn ty.own srcOut)
    (sizeEq : (ty.size : Int) = size) :
    typedBody E L C (.hasty dst dstOut :: .hasty src srcOut :: rest) e ⊢
      typedBody E L C T (.letIn .anon (sumMemcpyExpr tag size dst src) e) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_sum_memcpy E L C T rest tag types ty dstIn dstOut srcIn srcOut dst src e size closed nonnegative sty sumEq extract lookup write read sizeEq

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
