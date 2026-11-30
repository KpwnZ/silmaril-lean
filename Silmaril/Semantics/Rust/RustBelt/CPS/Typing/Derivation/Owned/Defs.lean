module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Defs

/-!
Syntax derivations for owning-pointer rules of the RustBelt
[appendix §1.4.5](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=11).
The rules use the pinned λRust
[allocation and deletion](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L221-304),
[let and path](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-190),
[memcpy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L244-291),
[sum initialization](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L184-264),
[owned case](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_sum.v#L11-55),
[owned product contexts](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product_split.v#L86-138),
[continuation-context inclusion](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L69-114),
[recursive continuation definition](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L28-43),
[nonrecursive continuation definition](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L45-59),
and [jump](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont.v#L11-26).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Lifetime Packed

/-- Unit has zero width. Products lay out their fields adjacently, and
sums reserve a tag and space for the largest variant. -/
inductive Layout where
  | unit
  | sum (variants : List Layout)
  | product (fields : List Layout)

mutual
  def Layout.width : Layout → Nat
    | .unit => 0
    | .sum variants => 1 + maxWidth variants
    | .product fields => totalWidth fields

  def maxWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => max ty.width (maxWidth rest)

  def totalWidth : List Layout → Nat
    | [] => 0
    | ty :: rest => ty.width + totalWidth rest
end

/-- The two forms of pointee in an owned context entry. -/
inductive Contents where
  | uninit (width : Nat)
  | initialized (layout : Layout)

def Contents.width : Contents → Nat
  | .uninit n => n
  | .initialized ty => ty.width

/-- Whole allocation owners and slices with their original allocation denominator. -/
inductive Slot where
  | whole (contents : Contents)
  | slice (allocation : Nat) (contents : Contents)

def Slot.contents : Slot → Contents
  | .whole ty | .slice _ ty => ty

def Slot.allocation : Slot → Nat
  | .whole ty => ty.width
  | .slice n _ => n

/-- Hasty owning pointers at CPS paths, with linear context extraction by permutation. -/
abbrev Context := List (Expr × Slot)

/-- A variable or a frozen constant offset of a scoped path. -/
inductive PathBound (scope : List String) : Expr → Prop where
  | var {x : String} : x ∈ scope → PathBound scope (.var x)
  | offset {p : Expr} {n : Int} :
      PathBound scope p → PathBound scope (.binOp .offset p (.lit (.int n)))

/-- Frozen prefix-sum offsets with the same allocation denominator on every slice. -/
def productParts (p : Expr) (n : Nat) : List Layout → Nat → Context
  | [], _ => []
  | ty :: rest, off => (productOffsetPath p off, .slice n (.initialized ty)) ::
      productParts p n rest (off + ty.width)

/-- A linear extraction can permute the context, project a split product
field, or join a nonempty product from its exact field places. -/
inductive Extract : Expr → Slot → Context → Context → Prop where
  | perm {p slot T rest} : T.Perm ((p, slot) :: rest) → Extract p slot T rest
  | splitProduct {p q owner slot fields T frame rest}
      (layout : owner.contents = .initialized (.product fields))
      (take : T.Perm ((p, owner) :: frame))
      (field : (productParts p owner.allocation fields 0).Perm ((q, slot) :: rest)) :
      Extract q slot T (rest ++ frame)
  | mergeProduct {p owner fields T rest}
      (layout : owner.contents = .initialized (.product fields)) (nonempty : fields ≠ [])
      (take : T.Perm (productParts p owner.allocation fields 0 ++ rest)) :
      Extract p owner T rest

/-- Consume a context in contract order, one linear extraction per argument.
The last extraction must leave an empty context. -/
inductive ExtractInputs : Context → Context → Prop where
  | nil : ExtractInputs [] []
  | cons {p slot T rest inputs} :
      Extract p slot T rest → ExtractInputs rest inputs → ExtractInputs T ((p, slot) :: inputs)

/-- Every argument supplies the owned slot at the same vector index. -/
def argumentContext {n : Nat} (names : Vector String n) (slots : Vector Slot n) : Context :=
  (names.zipWith (fun name slot => (Expr.var name, slot)) slots).toList

/-- The active local name and the ordered slots of its argument contract. -/
structure LocalTarget where
  name : String
  arity : Nat
  slots : Vector Slot arity

/-- Local continuation contracts in lexical order, with the newest first. -/
abbrev LocalTargets := List LocalTarget

/-- A jump uses the named target with exactly the declared arity and slots. -/
def LocalTargets.Lookup (K : LocalTargets) (name : String) {n : Nat} (slots : Vector Slot n) : Prop :=
  ⟨name, n, slots⟩ ∈ K

/-- Frozen continuation-context weakening and permutation for unchanged contracts. -/
def LocalTargets.Incl (available required : LocalTargets) : Prop :=
  required ⊆ available

/-- Frozen structural product changes with a frame. Packing a leading unit
is the instance of product unit equivalence used to initialize the client. -/
inductive ProductContext : Context → Context → Prop where
  | split {p owner fields T frame}
      (layout : owner.contents = .initialized (.product fields))
      (take : T.Perm ((p, owner) :: frame)) :
      ProductContext T (productParts p owner.allocation fields 0 ++ frame)
  | merge {p owner fields T frame}
      (layout : owner.contents = .initialized (.product fields)) (nonempty : fields ≠ [])
      (take : T.Perm (productParts p owner.allocation fields 0 ++ frame)) :
      ProductContext T ((p, owner) :: frame)
  | packUnit {p ty T frame} (take : T.Perm ((p, .whole (.initialized ty)) :: frame)) :
      ProductContext T ((p, .whole (.initialized (.product [.unit, ty]))) :: frame)

/-- The three linear entries of the split branch of frozen owned case. -/
def caseParts (p : Expr) (n : Nat) (types : List Layout) (payload : Layout) : Context :=
  [(.binOp .offset p (.lit (.int 0)), .slice n (.uninit 1)),
   (sumPayloadPath p, .slice n (.initialized payload)),
   (.binOp .offset p (.lit (.int (1 + (payload.width : Int)))),
      .slice n (.uninit (maxWidth types - payload.width)))]

/-- A branch selects the split or whole context of frozen owned case. -/
inductive CaseMode where
  | split
  | whole

def caseContext (p : Expr) (owner : Slot) (types : List Layout) (payload : Layout)
    (rest : Context) : CaseMode → Context
  | .split => caseParts p owner.allocation types payload ++ rest
  | .whole => (p, owner) :: rest

/-- A syntax-directed body derivation with a single unary return
continuation expecting a boxed unit and a lexical list of local targets.
Local targets have arbitrary arities. Binders are named and fresh in the enclosing scope. -/
inductive Body (ret : String) :
    List String → Context → Expr → (localCont : LocalTargets := []) → Prop where
  /-- Frozen allocation and let. The new box has uninitialized contents. -/
  | new {localCont scope T x n next} (fresh : x ∉ scope)
      (tail : Body ret (x :: scope) ((.var x, .whole (.uninit n)) :: T) next localCont) :
      Body ret scope T (.letIn (.named x) (newExpr (n : Int)) next) localCont
  /-- Frozen letpath, consuming exactly the extracted entry and renaming its path. -/
  | letpath {localCont scope T rest x p slot next} (fresh : x ∉ scope) (bound : PathBound scope p)
      (take : Extract p slot T rest)
      (tail : Body ret (x :: scope) ((.var x, slot) :: rest) next localCont) :
      Body ret scope T (.letIn (.named x) p next) localCont
  /-- Frozen deletion of an exactly sized whole box. -/
  | delete {localCont scope T rest p ty next} (bound : p ∈ scope)
      (take : Extract (.var p) (.whole ty) T rest) (tail : Body ret scope rest next localCont) :
      Body ret scope T (.letIn .anon (deleteExpr (ty.width : Int) (.var p)) next) localCont
  /-- Frozen unit injection. Retype the destination while its unwritten tail
  becomes padding. -/
  | sumUnit {localCont scope T rest p variants next} {tag : Nat} (bound : p ∈ scope)
      (lookup : variants[tag]? = some .unit)
      (take : T.Perm ((.var p, .whole (.uninit (Layout.sum variants).width)) :: rest))
      (tail : Body ret scope ((.var p, .whole (.initialized (.sum variants))) :: rest) next localCont) :
      Body ret scope T (.letIn .anon (sumUnitExpr (tag : Int) (.var p)) next) localCont
  /-- Frozen sum payload memcpy with an owning move source. The source
  keeps its allocation and becomes uninitialized. -/
  | sumMove {localCont scope T rest dst src payload variants next} {tag : Nat}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (lookup : variants[tag]? = some payload)
      (take : T.Perm ((.var dst, .whole (.uninit (Layout.sum variants).width)) ::
        (.var src, .whole (.initialized payload)) :: rest))
      (tail : Body ret scope ((.var dst, .whole (.initialized (.sum variants))) ::
        (.var src, .whole (.uninit payload.width)) :: rest) next localCont) :
      Body ret scope T (.letIn .anon (sumMemcpyExpr (tag : Int) (payload.width : Int)
        (.var dst) (.var src)) next) localCont
  /-- Frozen memcpy using read_own_move and write_own on whole boxes. -/
  | move {localCont scope T rest dst src ty next}
      (dstBound : dst ∈ scope) (srcBound : src ∈ scope)
      (take : T.Perm ((.var dst, .whole (.uninit ty.width)) :: (.var src, .whole ty) :: rest))
      (tail : Body ret scope ((.var dst, .whole ty) :: (.var src, .whole (.uninit ty.width)) :: rest) next localCont) :
      Body ret scope T (.letIn .anon (memcpyExpr (.var dst) (.lit (.int ty.width)) (.var src)) next) localCont
  /-- Frozen owned case. The same index selects the layout, expression, and
  choice of branch context. Branches may choose either context independently. -/
  | caseOwn {localCont scope T rest p owner variants} (arms : List (Expr × CaseMode))
      (bound : PathBound scope p)
      (sum : owner.contents = .initialized (.sum variants))
      (take : Extract p owner T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        Body ret scope (caseContext p owner variants payload rest mode) e localCont) :
      Body ret scope T (.case (.read .na1 p) (arms.map Prod.fst)) localCont
  /-- Rejoin the three slices of a whole allocation as uninitialized cells
  and delete at the original base. The tag requires no type information. -/
  | deleteParts {localCont scope T rest p variants payload next} (bound : PathBound scope p)
      (variant : payload ∈ variants)
      (take : T.Perm (caseParts p (Layout.sum variants).width variants payload ++ rest))
      (tail : Body ret scope rest next localCont) :
      Body ret scope T (.letIn .anon (deleteExpr ((Layout.sum variants).width : Int) p) next) localCont
  /-- The contextual instance of F-consequence for checked product changes. -/
  | productContext {localCont scope T U e} (changeCtx : ProductContext T U) (tail : Body ret scope U e localCont) :
      Body ret scope T e localCont
  /-- The continuation-context component of frozen F-consequence. -/
  | contContext {localCont required scope T e} (incl : LocalTargets.Incl localCont required)
      (tail : Body ret scope T e required) : Body ret scope T e localCont
  /-- Frozen unary jump consuming the singleton boxed unit input. The
  zero-width uninitialized box is admissible by the frozen unit equivalence. -/
  | jump {localCont scope T p ty} (retBound : ret ∈ scope) (bound : p ∈ scope)
      (unit : ty = .initialized .unit ∨ ty = .uninit 0) (take : T.Perm [(.var p, .whole ty)]) :
      Body ret scope T (.app (.var ret) [.var p]) localCont

  /-- Frozen nonrecursive continuation definition. The continuation can capture
  surrounding values. Its linear context consists solely of the declared
  arguments. The body sees the earlier targets, and the new target is
  scoped to the remainder. -/
  | letCont {localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret (params.toList ++ scope) (argumentContext params slots) cont localCont)
      (tail : Body ret (label :: scope) T next (⟨label, n, slots⟩ :: localCont)) :
      Body ret scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont
  /-- Frozen recursive continuation definition. The body has the declared
  argument resources and can jump to its own contract or an earlier target. -/
  | letContRec {localCont n scope T label cont next} (params : Vector String n) (slots : Vector Slot n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (continuation : Body ret (label :: (params.toList ++ scope)) (argumentContext params slots)
        cont (⟨label, n, slots⟩ :: localCont))
      (tail : Body ret (label :: scope) T next (⟨label, n, slots⟩ :: localCont)) :
      Body ret scope T (.letCont (.named label) (params.toList.map Binder.named) cont next) localCont
  /-- Frozen jump to a lexical local target, with the full ordered input context. -/
  | jumpLocal {localCont n scope T label} {slots : Vector Slot n} (args : Vector String n)
      (bound : ∀ p ∈ args.toList, p ∈ scope)
      (targetBound : label ∈ scope) (target : LocalTargets.Lookup localCont label slots)
      (take : ExtractInputs T (argumentContext args slots)) :
      Body ret scope T (.app (.var label) (args.toList.map Expr.var)) localCont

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
    | .product fields => packedProduct (interpVariants fields)

  noncomputable def interpVariants : List Layout → List (PackedType GF)
    | [] => []
    | ty :: rest => ty.interp :: interpVariants rest
end

noncomputable def Contents.own : Contents → Ownership GF
  | .uninit n => uninitOwnership n
  | .initialized ty => ty.interp.own

noncomputable def Slot.own : Slot → Ownership GF
  | .whole ty => boxOwnership ty.width ty.own
  | .slice n ty => Borrow.ownPtrOwnership n ty.width ty.own

noncomputable def Context.interp (env : Environment) (T : Context) : TypeCtx GF :=
  T.map fun (p, slot) => .hasty (env.close p) slot.own

/-- The interpreted linear input, in the frozen order of the argument vector. -/
noncomputable def ownedInputs {n : Nat} (slots : Vector Slot n) (args : Vector Value n) : TypeCtx GF :=
  (args.zipWith (fun v slot => TypeCtxEntry.hasty v.toExpr slot.own) slots).toList

/-- The semantic contract of a named local continuation. -/
noncomputable def ownedEntry {n : Nat} (L : LocalCtx) (slots : Vector Slot n) (k : Value) : ContCtxEntry GF :=
  ⟨k, L, n, ownedInputs slots⟩

/-- The semantic contract of the outer return continuation. -/
noncomputable def returnEntry (L : LocalCtx) (k : Value) : ContCtxEntry GF :=
  ⟨k, L, 1, fun args => [.hasty (args[0]).toExpr (boxOwnership 0 unitOwnership)]⟩

/-- Interpret each lexical local in order with its resolved value, followed by
the outer return. Every entry carries the same local lifetime context. -/
inductive ContinuationsInterp (L : LocalCtx) (ret : String) (env : Environment) :
    LocalTargets → ContCtx GF → Prop where
  | nil {k : Value} (resolved : env.close (.var ret) = k.toExpr) :
      ContinuationsInterp L ret env [] [returnEntry L k]
  | cons {target : LocalTarget} {K : LocalTargets} {k : Value} {C : ContCtx GF}
      (resolved : env.close (.var target.name) = k.toExpr) (tail : ContinuationsInterp L ret env K C) :
      ContinuationsInterp L ret env (target :: K) (ownedEntry L target.slots k :: C)

end Interpretation

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
