module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs

/-!
Ownership and access judgments for an existing unique reference in the frozen
RustBelt POPL 2018 artifact at `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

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

/-- The semantic aliveness premise `lctx_lft_alive`. It lends a positive
fraction at the requested lifetime and restores the context at its original
fraction when that exact loan is returned. -/
def LocalLifetimeAlive (E : ExternalCtx) (L : LocalCtx) (κ : Lft) : Prop :=
  ∀ (F : CoPset) (qL : Qp), ↑lftN ⊆ F →
    ⊢ externalCtx E -∗ localCtxAt qL L ={F}=∗
      ∃ q : Qp, lft_tok G.atomicName q κ ∗ (lft_tok G.atomicName q κ ={F}=∗ localCtxAt qL L)

/-- Full points-to and pointee ownership for the same thread and value vector,
the source's `l ↦∗: ty.(ty_own) tid`. -/
def ownedCells (l : Location) (own : Ownership GF) (tid : NaInvPoolName) : IProp GF :=
  iprop(∃ vs, mapstoVec l 1 vs ∗ own tid vs)

/-- The `ty_own` arm of
[`uniq_bor.v:11–17`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L11-17).
The singleton location owns an ordinary borrow of its pointee payload. -/
noncomputable def uniqOwnership (κ : Lft) (own : Ownership GF) : Ownership GF
  | tid, [.lit (.loc l)] => bor G.atomicName G.intersectionName κ (ownedCells l own tid)
  | _, _ => iprop(False)

/-- The namespace of the source's semantic types. -/
def lrustN : Namespace := nroot .@ "lrust"

/-- The ownership interpretation of
[`programs.v:58–64`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L58-64).
The close wand accepts a delayed replacement vector and its ownership. -/
noncomputable def typedWrite (E : ExternalCtx) (L : LocalCtx)
    (input : Ownership GF) (size : Nat) (own output : Ownership GF) : IProp GF :=
  iprop(□ ∀ (v : Value) (tid : NaInvPoolName) (F : CoPset) (qL : Qp),
    ⌜(↑lftN ∪ ↑lrustN : CoPset) ⊆ F⌝ -∗
    lftCtx -∗ externalCtx E -∗ localCtxAt qL L -∗ input tid [v] ={F}=∗
      ∃ (l : Location) (vs : List Value), ⌜vs.length = size ∧ v = .lit (.loc l)⌝ ∗
        mapstoVec l 1 vs ∗ (▷ ownedCells l own tid ={F}=∗ localCtxAt qL L ∗ output tid [v]))

/-- The `copy_persistent` field of the source
[`Copy` class](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type.v#L392-402).
This ownership projection suffices to copy the delayed pointee ownership. -/
def OwnershipCopy (own : Ownership GF) : Prop :=
  ∀ tid vs, Persistent (own tid vs)

/-- The ownership interpretation of
[`programs.v:71–78`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L71-78).
The close wand takes back the points-to fraction for the same vector and
restores the pool token, the local context and the reference ownership. -/
noncomputable def typedRead (E : ExternalCtx) (L : LocalCtx)
    (input own output : Ownership GF) : IProp GF :=
  iprop(□ ∀ (v : Value) (tid : NaInvPoolName) (F : CoPset) (qL : Qp),
    ⌜(↑lftN ∪ ↑lrustN : CoPset) ⊆ F⌝ -∗
    lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid F -∗
    localCtxAt qL L -∗ input tid [v] ={F}=∗
      ∃ (l : Location) (vs : List Value) (q : Qp), ⌜v = .lit (.loc l)⌝ ∗
        mapstoVec l q vs ∗ (▷ own tid vs) ∗
          (mapstoVec l q vs ={F}=∗
            NonAtomicInvariant.own tid F ∗ localCtxAt qL L ∗ output tid [v]))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
