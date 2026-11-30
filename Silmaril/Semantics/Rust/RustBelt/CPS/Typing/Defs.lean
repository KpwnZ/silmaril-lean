module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Adequacy.Thms
public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms
public import Iris.Instances.Lib.NaInvariants

/-!
The direct entry of [POPL 2018 Theorem 7.2](https://doi.org/10.1145/3158154),
specialized to the empty external lifetime context of frozen
[`typing/soundness.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v).
The ghost resource bundle follows its `typePreG` and `typeΣ` and
[`type.v:9–14`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L9-14).

The semantic premise unfolds the nullary case of
[`function.v:23–31,143–145`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L23-31)
and the empty-external-context instance of
[`programs.v:11–15,49–54,81–88`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L81-88).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.Algebra Iris.BI Iris.Std Auth Lifetime

/-- The lifetime, non-atomic invariant and fractional borrow functors of the typing model.
The fractional borrow functor has no name to allocate at entry. -/
class TypeResources (GF : BundledGFunctors) extends BoxG GF, NaInvG GF where
  atomic : ElemG GF (constOF (Auth AtomicMap))
  intersections : ElemG GF (constOF (Auth IntersectionGhostMap))
  borrows : ElemG GF (constOF (Auth BorrowGhostMap))
  counts : ElemG GF (constOF (Auth Nat))
  inheritance : ElemG GF (constOF (Auth InheritanceGhost))
  fractions : ElemG GF (constOF Qp)

attribute [reducible, instance] TypeResources.atomic TypeResources.intersections
  TypeResources.borrows TypeResources.counts TypeResources.inheritance TypeResources.fractions

class TypePreG (GF : BundledGFunctors) extends LRustPreG GF, TypeResources GF

/-- Typing after heap and lifetime initialization. The thread's non-atomic invariant
pool token is owned separately by that thread. -/
class TypeG (GF : BundledGFunctors) extends LRustG GF, TypeResources GF where
  atomicName : GName
  intersectionName : GName

/-- Extend an allocated λRust heap model with the recursive lifetime registry. -/
@[instance_reducible] def TypeG.withLifetimes {GF : BundledGFunctors} [LRustG GF] [TypeResources GF]
    (atomicName intersectionName : GName) : TypeG GF where
  toLRustG := inferInstance
  toTypeResources := inferInstance
  atomicName := atomicName
  intersectionName := intersectionName

/-- The closed bundle keeps the heap/invariant functors at the indices of `LRustGF`. -/
noncomputable def typeSigma : BundledGFunctors
  | 6 => ⟨BoxF⟩
  | 7 => ⟨constOF (Auth AtomicMap)⟩
  | 8 => ⟨constOF (Auth IntersectionGhostMap)⟩
  | 9 => ⟨constOF (Auth BorrowGhostMap)⟩
  | 10 => ⟨constOF (Auth Nat)⟩
  | 11 => ⟨constOF (Auth InheritanceGhost)⟩
  | 12 => ⟨NaInvF⟩
  | 13 => ⟨constOF Qp⟩
  | n => LRustGF n

instance : TypePreG typeSigma where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3
  cells := by exists 4
  blocks := by exists 5
  toBoxG := { elemG := by exists 6 }
  atomic := by exists 7
  intersections := by exists 8
  borrows := by exists 9
  counts := by exists 10
  inheritance := by exists 11
  toNaInvG := ⟨by exists 12⟩
  fractions := by exists 13

/-- The source's closed unary lambda `λ: [<>], #☠`. -/
def exitCont : Value := .recursive .anon [.anon] (.lit .poison) rfl

def entry (main : Value) : Expr := .app main.toExpr [exitCont.toExpr]

/-- Close the unary recursive body with its own function and its actual argument. -/
def unaryBody (self param : Binder) (body : Expr) (arg : Value) : Expr :=
  Expr.substBinder self (.recursive self [param] body) (Expr.substBinder param arg.toExpr body)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

noncomputable def lftCtx : IProp GF := recursive_lifetime_ctx G.atomicName G.intersectionName

instance : Persistent (lftCtx (GF := GF)) :=
  recursive_lifetime_ctx_persistent G.atomicName G.intersectionName

/-- The interpretation of a local lifetime entry `κ ⊑ₗ parents`, including its
boxed ending wand. The empty parent list intersects to `static`. -/
noncomputable def localLifetime (κ : Lft) (parents : List Lft) : IProp GF :=
  iprop(∃ fresh : Lft, ⌜κ = lft_intersect (parents.foldr lft_intersect static) fresh⌝ ∗
    lft_tok G.atomicName 1 fresh ∗
    □ (lft_tok G.atomicName 1 fresh ={↑lftN}[∅]▷=∗ lft_dead G.atomicName fresh))

/-- The local lifetime context at full fraction. -/
noncomputable def localCtx : List (Lft × List Lft) → IProp GF
  | [] => iprop(True)
  | (κ, parents) :: rest => iprop(localLifetime κ parents ∗ localCtx rest)

/-- Ownership of a singleton value at `box unit`. It must be a location.
The owned value vector of unit is empty, with empty points-to and no freeability
obligation (`product.v` and `own.v`). -/
def boxUnitOwn (v : Value) : IProp GF :=
  iprop(⌜∃ l : Operational.Location, v = Value.lit (.loc l)⌝)

/-- The singleton continuation context from the nullary `fn` interpretation.
The source vector of length one is represented by its sole element. Its type
context is the single already-evaluated path at `box unit`. -/
noncomputable def mainCont (κ : Lft) (k : Value) (tid : NaInvPoolName) : IProp GF :=
  iprop(∀ arg : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx [(κ, [])] -∗
    boxUnitOwn arg -∗ WP (Expr.app k.toExpr [arg.toExpr]) {{ _v, ⌜True⌝ }})

/-- The `typed_body` of the source `main_type`. The external lifetime context and
the argument type context are empty. -/
noncomputable def mainBody (κ : Lft) (k : Value) (body : Expr) : IProp GF :=
  iprop(∀ tid : NaInvPoolName, lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗
    localCtx [(κ, [])] -∗ mainCont κ k tid -∗ WP body {{ _v, ⌜True⌝ }})

/-- Ownership at `fn(∅) → unit`. The closure binds self and the return continuation.
The later guards the boxed body contract for every call lifetime and continuation.
The substitutions follow the right fold of `subst_v`. -/
noncomputable def mainOwn (main : Value) : IProp GF :=
  iprop(∃ (self ret : Binder) (body : Expr) (closed : body.Closed (Binder.names [self, ret])),
    ⌜main = Value.recursive self [ret] body closed⌝ ∗
      ▷ ∀ (κ : Lft) (k : Value), □ mainBody κ k
        (unaryBody self ret body k))

/-- The interface used by the entry proof. The source value judgment specializes
to this interface by choosing an empty external context. -/
def TypedMain (main : Value) : Prop :=
  ∀ L : List (Lft × List Lft),
    ⊢ ∀ tid : NaInvPoolName, lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      WP main.toExpr {{ v, NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗ mainOwn v }}

abbrev ExternalCtx := List (Lft × Lft)
abbrev LocalCtx := List (Lft × List Lft)

/-- The local entry and context of
[`lft_contexts.v:43–60`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L43-60).
The fraction applies to the fresh token. The ending wand still requires a full token. -/
noncomputable def localLifetimeAt (q : Qp) (κ : Lft) (parents : List Lft) : IProp GF :=
  iprop(∃ fresh : Lft, ⌜κ = lft_intersect (parents.foldr lft_intersect static) fresh⌝ ∗
    lft_tok G.atomicName q fresh ∗
    □ (lft_tok G.atomicName 1 fresh ={↑lftN}[∅]▷=∗ lft_dead G.atomicName fresh))

noncomputable def localCtxAt (q : Qp) : LocalCtx → IProp GF
  | [] => iprop(True)
  | (κ, parents) :: rest => iprop(localLifetimeAt q κ parents ∗ localCtxAt q rest)

/-- Frozen [`lifetime/model/definitions.v:187–190`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lifetime/model/definitions.v#L187-190).
Inclusion transfers a live token to the larger lifetime with a restoration
wand. Death propagates in the opposite direction. All updates use the lifetime mask. -/
noncomputable def lifetimeIncl (κ κ' : Lft) : IProp GF :=
  iprop(□ ((∀ q : Qp, lft_tok G.atomicName q κ ={↑lftN}=∗
    ∃ q' : Qp, lft_tok G.atomicName q' κ' ∗
      (lft_tok G.atomicName q' κ' ={↑lftN}=∗ lft_tok G.atomicName q κ)) ∗
    (lft_dead G.atomicName κ' ={↑lftN}=∗ lft_dead G.atomicName κ)))

instance (κ κ' : Lft) : Persistent (lifetimeIncl (GF := GF) κ κ') := by
  unfold lifetimeIncl
  infer_instance

/-- Frozen [`lft_contexts.v:29–60`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/lft_contexts.v#L29-60).
External entries are persistent lifetime inclusions. The program judgments use
the local context at fraction one, as given by `localCtx`. -/
noncomputable def externalCtx : ExternalCtx → IProp GF
  | [] => iprop(True)
  | (κ, κ') :: rest => iprop(lifetimeIncl κ κ' ∗ externalCtx rest)

/-- The external context can be reused across calls. -/
instance (E : ExternalCtx) : Persistent (externalCtx (GF := GF) E) := by
  induction E with
  | nil => exact inferInstanceAs (Persistent iprop(⌜True⌝))
  | cons entry rest ih =>
    exact inferInstanceAs (Persistent iprop(lifetimeIncl entry.1 entry.2 ∗ externalCtx rest))

/-- The `ty_own` projection of the frozen semantic type
[`type.v:22–48`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L22-48).
The program judgments below only inspect this projection. -/
abbrev Ownership (GF : BundledGFunctors) := NaInvPoolName → List Value → IProp GF

/-- The `copy_persistent` field of the source
[`Copy` class](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L392-402).
The same persistent ownership supports hasty context extraction and unique reads. -/
def OwnershipCopy (own : Ownership GF) : Prop :=
  ∀ tid vs, Persistent (own tid vs)

inductive TypeCtxEntry (GF : BundledGFunctors) where
  | hasty (path : Expr) (own : Ownership GF)
  | blocked (path : Expr) (κ : Lft) (own : Ownership GF)

abbrev TypeCtx (GF : BundledGFunctors) := List (TypeCtxEntry GF)

/-- Path evaluation and the two entry interpretations from
[`type_context.v:25–33,65–84,113–115`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L25-33). -/
def evalPath (path : Expr) : Option Value :=
  match path with
  | .binOp .offset base (.lit (.int n)) =>
    match evalPath base with
    | some (.lit (.loc l)) => some (.lit (.loc (l.shift n)))
    | _ => none
  | path => path.toValue

noncomputable def typeCtxEntry (tid : NaInvPoolName) : TypeCtxEntry GF → IProp GF
  | .hasty p own => iprop(∃ v, ⌜evalPath p = some v⌝ ∗ own tid [v])
  | .blocked p κ own =>
    iprop(∃ v, ⌜evalPath p = some v⌝ ∗ (lft_dead G.atomicName κ ={⊤}=∗ own tid [v]))

noncomputable def typeCtx (tid : NaInvPoolName) : TypeCtx GF → IProp GF
  | [] => iprop(True)
  | x :: rest => iprop(typeCtxEntry tid x ∗ typeCtx tid rest)

/-- Frozen [`cont_context.v:10–31`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/cont_context.v#L10-31).
The continuation contract checks arity, local lifetimes and argument ownership. -/
structure ContCtxEntry (GF : BundledGFunctors) where
  continuation : Value
  lifetimes : LocalCtx
  arity : Nat
  inputs : Vector Value arity → TypeCtx GF

abbrev ContCtx (GF : BundledGFunctors) := List (ContCtxEntry GF)

noncomputable def contCtxEntry (tid : NaInvPoolName) (x : ContCtxEntry GF) : IProp GF :=
  iprop(∀ args : Vector Value x.arity, NonAtomicInvariant.own tid ⊤ -∗
    localCtx x.lifetimes -∗ typeCtx tid (x.inputs args) -∗
    WP (Expr.app x.continuation.toExpr (args.toList.map Value.toExpr)) {{ _v, ⌜True⌝ }})

noncomputable def contCtx (tid : NaInvPoolName) (C : ContCtx GF) : IProp GF :=
  iprop(∀ x : ContCtxEntry GF, ⌜x ∈ C⌝ -∗ contCtxEntry tid x)

/-- Frozen [`programs.v:11–16,49–54,81–88`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L11-16).
The body consumes a continuation context. The instruction returns the pool
token, the local context and its result-dependent type context. Both WPs use
the full mask and require a non-stuck expression. -/
noncomputable def typedBody (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (e : Expr) : IProp GF :=
  iprop(∀ tid : NaInvPoolName, lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗
    localCtx L -∗ contCtx tid C -∗ typeCtx tid T -∗ WP e {{ _v, ⌜True⌝ }})

noncomputable def typedInstruction (E : ExternalCtx) (L : LocalCtx) (T : TypeCtx GF)
    (e : Expr) (result : Value → TypeCtx GF) : IProp GF :=
  iprop(∀ tid : NaInvPoolName, lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗
    localCtx L -∗ typeCtx tid T -∗ WP e {{ v,
      NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗ typeCtx tid (result v) }})

def TypedVal (v : Value) (own : Ownership GF) : Prop :=
  ∀ (E : ExternalCtx) (L : LocalCtx),
    ⊢ typedInstruction E L [] v.toExpr (fun result => [.hasty result.toExpr own])

/-- The ownership of the empty product
[`product.v:14–18,156–160`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/product.v#L156-160). -/
def unitOwnership : Ownership GF := fun _ vs => iprop(⌜vs = []⌝)

/-- The ownership projection of `box` at a type of the given size.
The two laters and the zero-size freeability case are explicit.
[`own.v:12–17,23–32,49–62,152`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L49-62). -/
noncomputable def boxOwnership (size : Nat) (own : Ownership GF) : Ownership GF
  | tid, [.lit (.loc l)] =>
      let dispose := match size with
        | 0 => iprop(True)
        | n + 1 => freeable l 1 (n + 1)
      iprop((▷ ∃ vs, mapstoVec l 1 vs ∗ own tid vs) ∗ ▷ dispose)
  | _, _ => iprop(False)

def returnCont (κ : Lft) (k : Value) (own : Ownership GF) : ContCtxEntry GF :=
  ⟨k, [(κ, [])], 1, fun args => [.hasty (args[0]).toExpr own]⟩

/-- Ownership at the nullary instance of [`function.v:11–31,143–148`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L11-31).
The closure's parameter list has exactly the continuation binder. The unique
length-zero argument vector is eliminated. The abstract parameter, lifetime
and continuation are quantified in that order, inside the later and outside the box. -/
noncomputable def nullaryFnOwnership {A : Type} (E : A → Lft → ExternalCtx)
    (resultSize : A → Nat) (resultOwn : A → Ownership GF) : Ownership GF :=
  fun _ vs => iprop(∃ (self ret : Binder) (body : Expr)
      (closed : body.Closed (Binder.names [self, ret])),
    ⌜vs = [Value.recursive self [ret] body closed]⌝ ∗
      ▷ ∀ (x : A) (κ : Lft) (k : Value), □
        typedBody (E x κ) [(κ, [])] [returnCont κ k (boxOwnership (resultSize x) (resultOwn x))]
          [] (unaryBody self ret body k))

/-- `main_type` in frozen [`soundness.v:23–32`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L23-32).
The empty product adds neither well-formedness nor outlives constraints to the
declared empty function context. -/
noncomputable def mainType : Ownership GF :=
  nullaryFnOwnership (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
