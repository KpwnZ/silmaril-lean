module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms

/-!
Syntax derivations for the whole-box instances of the RustBelt
[appendix §1.4.5](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11).
The rules use the pinned λRust
[allocation and deletion](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L221-304),
[let and path](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-190),
[memcpy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-291),
[sum initialization](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L184-264),
and [jump](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L11-26).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Lifetime Packed

/-- The initialized pointees of this fragment. Unit is the empty product.
Sum layout reserves one tag cell and the width of the largest variant. -/
inductive Layout where
  | unit
  | sum (variants : List Layout)

mutual
  def Layout.width : Layout → Nat
    | .unit => 0
    | .sum variants => 1 + maxWidth variants

  def maxWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => max ty.width (maxWidth rest)
end

/-- The two forms of pointee in an owned, whole-allocation entry. -/
inductive Contents where
  | uninit (width : Nat)
  | initialized (layout : Layout)

def Contents.width : Contents → Nat
  | .uninit n => n
  | .initialized ty => ty.width

/-- A list of hasty whole boxes at variable paths. Each instruction
extracts its inputs by a permutation and preserves the remaining entries. -/
abbrev Context := List (String × Contents)

/-- A syntax-directed body derivation with a single unary return
continuation expecting a boxed unit. Its rules inspect the open CPS
expression directly. Box binders are named and fresh in the current scope. -/
inductive Body (ret : String) : List String → Context → Expr → Prop where
  /-- Frozen allocation and let. The new box has uninitialized contents. -/
  | new {scope T x n next} (fresh : x ∉ scope)
      (tail : Body ret (x :: scope) ((x, .uninit n) :: T) next) :
      Body ret scope T (.letIn (.named x) (newExpr (n : Int)) next)
  /-- Frozen letpath, consuming exactly the extracted entry and renaming its path. -/
  | letpath {scope T rest x p ty next} (fresh : x ∉ scope) (bound : p ∈ scope)
      (take : T.Perm ((p, ty) :: rest))
      (tail : Body ret (x :: scope) ((x, ty) :: rest) next) :
      Body ret scope T (.letIn (.named x) (.var p) next)
  /-- Frozen deletion of an exactly sized whole box. -/
  | delete {scope T rest p ty next} (bound : p ∈ scope)
      (take : T.Perm ((p, ty) :: rest)) (tail : Body ret scope rest next) :
      Body ret scope T (.letIn .anon (deleteExpr (ty.width : Int) (.var p)) next)
  /-- Frozen unit injection. Retype the destination while its unwritten tail
  becomes padding. -/
  | sumUnit {scope T rest p variants next} {tag : Nat} (bound : p ∈ scope)
      (lookup : variants[tag]? = some .unit)
      (take : T.Perm ((p, .uninit (Layout.sum variants).width) :: rest))
      (tail : Body ret scope ((p, .initialized (.sum variants)) :: rest) next) :
      Body ret scope T (.letIn .anon (sumUnitExpr (tag : Int) (.var p)) next)
  /-- Frozen sum payload memcpy with an owning move source. The source
  keeps its allocation and becomes uninitialized. -/
  | sumMove {scope T rest dst src payload variants next} {tag : Nat}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (lookup : variants[tag]? = some payload)
      (take : T.Perm ((dst, .uninit (Layout.sum variants).width) ::
        (src, .initialized payload) :: rest))
      (tail : Body ret scope ((dst, .initialized (.sum variants)) ::
        (src, .uninit payload.width) :: rest) next) :
      Body ret scope T (.letIn .anon (sumMemcpyExpr (tag : Int) (payload.width : Int)
        (.var dst) (.var src)) next)
  /-- Frozen memcpy using read_own_move and write_own on whole boxes. -/
  | move {scope T rest dst src ty next}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (take : T.Perm ((dst, .uninit ty.width) :: (src, ty) :: rest))
      (tail : Body ret scope ((dst, ty) :: (src, .uninit ty.width) :: rest) next) :
      Body ret scope T (.letIn .anon (memcpyExpr (.var dst) (.lit (.int ty.width)) (.var src)) next)
  /-- Frozen unary jump consuming the singleton boxed unit input. The
  zero-width uninitialized box is admissible by the frozen unit equivalence. -/
  | jump {scope T p ty} (retBound : ret ∈ scope) (bound : p ∈ scope)
      (unit : ty = .initialized .unit ∨ ty = .uninit 0) (take : T.Perm [(p, ty)]) :
      Body ret scope T (.app (.var ret) [.var p])

abbrev Environment := List (String × Value)

def Environment.names (env : Environment) : List String := env.map Prod.fst

/-- Close variables using the existing CPS substitution. The newest
binding is installed last, after closing the surrounding scope. -/
def Environment.close (env : Environment) (e : Expr) : Expr :=
  env.foldl (fun body (x, v) => body.subst x v.toExpr) e

section Interpretation

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  noncomputable def Layout.interp : Layout → PackedType GF
    | .unit => packedUnit
    | .sum variants => packedSum (interpVariants variants)

  noncomputable def interpVariants : List Layout → List (PackedType GF)
    | [] => []
    | ty :: rest => ty.interp :: interpVariants rest
end

noncomputable def Contents.own : Contents → Ownership GF
  | .uninit n => uninitOwnership n
  | .initialized ty => ty.interp.own

noncomputable def Context.interp (env : Environment) (T : Context) : TypeCtx GF :=
  T.map fun (p, ty) => .hasty (env.close (.var p)) (boxOwnership ty.width ty.own)

/-- The semantic continuation context corresponding to the singleton
return continuation in the derivation. -/
noncomputable def returnEntry (L : LocalCtx) (k : Value) : ContCtxEntry GF :=
  ⟨k, L, 1, fun args => [.hasty (args[0]).toExpr (boxOwnership 0 unitOwnership)]⟩

end Interpretation

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
