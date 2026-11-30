module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.Std Iris.BI Iris.OFE Lifetime Shared
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `type_dist2` (`type.v:269–274`). Sharing stays at index `n`
while ownership is compared at indices strictly below `n`. -/
def typeDist2 (n : Nat) (a b : PackedType GF) : Prop :=
  a.size = b.size ∧
  (∀ tid vs, DistLater n (a.own tid vs) (b.own tid vs)) ∧
  (∀ κ tid l, a.shared κ tid l ≡{n}≡ b.shared κ tid l)

/-- Frozen `type_dist2_later` (`type.v:284–286`). -/
def typeDist2Later (n : Nat) (a b : PackedType GF) : Prop :=
  match n with
  | 0 => True
  | n + 1 => typeDist2 n a b

def TypeNonExpansive (T : PackedType GF → PackedType GF) : Prop :=
  ∀ n ⦃a b⦄, typeDist2 n a b → typeDist2 n (T a) (T b)

def TypeContractive (T : PackedType GF → PackedType GF) : Prop :=
  ∀ n ⦃a b⦄, typeDist2Later n a b → typeDist2 n (T a) (T b)

/-- Frozen `TyWf` (`type.v:56–61`) is separate from the semantic record. -/
structure TyWf (_ : PackedType GF) where
  lfts : List Lft
  wfE : ExternalCtx

def ty_outlives_E {ty : PackedType GF} (wf : TyWf ty) (κ : Lft) : ExternalCtx :=
  wf.lfts.map (fun α => (κ, α))

def ExternalCtxSat (E : ExternalCtx) (L : LocalCtx) (target : ExternalCtx) : Prop :=
  ∀ q : Qp, ⊢ localCtxAt q L -∗ □ (externalCtx E -∗ externalCtx target)

/-- Frozen `shr_bor_wf` (`shr_bor.v:19–20`). -/
def sharedRefWf (κ : Lft) (ty : PackedType GF) (wf : TyWf ty) : TyWf (sharedRef κ ty) :=
  ⟨[κ], wf.wfE ++ ty_outlives_E wf κ⟩

/-- The frozen boolean owns exactly the singleton integer 0 or 1
(`bool.v:12–21`). It is the approximation seed in `fixpoint.v:10`. -/
def boolOwnership : Ownership GF :=
  fun _ vs => iprop(⌜vs = [.lit (.int 0)] ∨ vs = [.lit (.int 1)]⌝)

def boolLayout : FracturedCopyLayout GF where
  size := 1
  own := boolOwnership
  own_size := by
    intro tid vs
    unfold boolOwnership
    iintro %h
    rcases h with rfl | rfl <;> ipureintro <;> rfl
  own_copy := by intro tid vs; unfold boolOwnership; infer_instance

noncomputable def boolPacked : PackedType GF :=
  packPointee (copyLayoutSharing boolLayout) 1 boolLayout.own_size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
