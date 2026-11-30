module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- The ownership and sharing fields of frozen `type.v:22–48` used by
this dereference rule. -/
structure PointeeSharing (GF : BundledGFunctors) [G : TypeG GF] where
  own : Ownership GF
  shared : Lft → NaInvPoolName → Location → IProp GF
  shared_persistent : ∀ κ tid l, Persistent (shared κ tid l)
  share : ∀ κ tid l q (F : CoPset), ↑lftN ⊆ F →
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l own tid) -∗
      lft_tok G.atomicName q κ ={F}=∗ shared κ tid l ∗ lft_tok G.atomicName q κ
  shorten : ∀ κ κ' tid l,
    ⊢ lft_incl G.atomicName κ' κ -∗ shared κ tid l -∗ shared κ' tid l

/-- Frozen delayed sharing (`util.v:50–71`). Use a step with the sharing
namespace masked out to obtain sharing and the same lifetime fraction. -/
noncomputable def delayedSharing (ty : PointeeSharing GF) (κ : Lft)
    (tid : NaInvPoolName) (l : Location) : IProp GF :=
  iprop(□ ∀ (F : CoPset) (q : Qp), ⌜(↑shrN ∪ ↑lftN : CoPset) ⊆ F⌝ -∗
    lft_tok G.atomicName q κ ={F}[F \ ↑shrN]▷=∗ ty.shared κ tid l ∗ lft_tok G.atomicName q κ)

/-- The shared arm of a unique reference (`uniq_bor.v:18–22`). The
pointer cell uses the singleton vector form of points-to ownership. -/
noncomputable def uniqShared (κ outer : Lft) (ty : PointeeSharing GF)
    (tid : NaInvPoolName) (l : Location) : IProp GF :=
  iprop(∃ inner : Location,
    fracturedBorrow outer (fun q => mapstoVec l q [.lit (.loc inner)]) ∗
    delayedSharing ty (lft_intersect κ outer) tid inner)

/-- The shared-reference ownership projection of `shr_bor.v:10–17`. -/
noncomputable def shrOwnership
    (shared : NaInvPoolName → Location → IProp GF) : Ownership GF
  | tid, [.lit (.loc l)] => shared tid l
  | _, _ => iprop(False)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
