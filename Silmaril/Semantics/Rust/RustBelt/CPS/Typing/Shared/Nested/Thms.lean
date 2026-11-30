module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `delay_sharing_nested` (`util.v:50–71`). A sharing invariant
remembers either the original indexed borrow or its initialized sharing. -/
theorem delay_sharing_nested (ty : PointeeSharing GF) (κ κ' target : Lft) (tid : NaInvPoolName)
    (l : Location) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ lft_incl G.atomicName target (lft_intersect κ κ') -∗
      bor G.atomicName G.intersectionName κ' (bor G.atomicName G.intersectionName κ
        (ownedCells l ty.own tid)) ={E}=∗ delayedSharing ty target tid l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.delay_sharing_nested ty κ κ' target tid l E hE

/-- Frozen sharing introduction for a unique reference (`uniq_bor.v:24–32`). -/
theorem share_uniq (ty : PointeeSharing GF) (κ outer : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName outer (ownedCells l (uniqOwnership κ ty.own) tid) -∗
      lft_tok G.atomicName q outer ={E}=∗ uniqShared κ outer ty tid l ∗ lft_tok G.atomicName q outer :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.share_uniq ty κ outer tid l q E hE

/-- Frozen `type_deref_shr_uniq_instr` (`borrow.v:174–195`). The outer
reference and the result are shared. The pointer cell contains a unique
reference and is read through a fractional loan. -/
theorem type_deref_shr_uniq_instr (ty : PointeeSharing GF) (E : ExternalCtx) (L : LocalCtx)
    (κ κ' : Lft) (p : Expr) (alive : LocalLifetimeAlive (GF := GF) E L κ)
    (incl : LocalLifetimeIncl (GF := GF) E L κ κ') :
    ⊢ typedInstruction E L [.hasty p (shrOwnership (uniqShared κ' κ ty))]
      (.read .na1 p) (fun v => [.hasty v.toExpr (shrOwnership (ty.shared κ))]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.type_deref_shr_uniq_instr ty E L κ κ' p alive incl

/-- Frozen `type_deref_shr_uniq` (`borrow.v:197–203`). -/
theorem type_deref_shr_uniq (ty : PointeeSharing GF) (E : ExternalCtx) (L : LocalCtx)
    (C : ContCtx GF) (T rest : TypeCtx GF) (κ κ' : Lft) (p : Expr)
    (alive : LocalLifetimeAlive (GF := GF) E L κ) (incl : LocalLifetimeIncl (GF := GF) E L κ κ')
    (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractHasty E L p (shrOwnership (uniqShared κ' κ ty)) T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr (shrOwnership (ty.shared κ)) :: rest)
      (Expr.substBinder x v.toExpr e)) ⊢ typedBody E L C T (Expr.letIn x (.read .na1 p) e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.type_deref_shr_uniq
    ty E L C T rest κ κ' p alive incl x e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
