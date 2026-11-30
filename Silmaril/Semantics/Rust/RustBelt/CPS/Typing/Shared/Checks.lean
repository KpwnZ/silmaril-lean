module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

-- Sharing returns the lent half-token. Rejoin the full token, end the
-- lifetime, and recover the owner payload while the shared assertion persists.
private theorem integer_share_end_recover (tid : NaInvPoolName) (l : Location) (z : Int) :
    ⊢ lftCtx -∗ (▷ mapstoVec l 1 [Value.lit (.int z)]) ={⊤}[∅]▷=∗
      ∃ κ : Lft, integerShared (lft_intersect κ κ) tid l ∗
        lft_dead G.atomicName κ ∗ ▷ ownedCells l integerOwnership tid := by
  iintro #HLft Hcells
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  have hTop : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ hTop $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create G.atomicName G.intersectionName κ (ownedCells l integerOwnership tid) ⊤ hTop $$
    Hctx [Hcells] with ⟨Hbor, Hreclaim⟩
  · inext
    iunfold ownedCells
    iexists [Value.lit (.int z)]
    iframe Hcells
    iunfold integerOwnership
    ipureintro
    exact ⟨z, rfl⟩
  have halves : lft_tok (GF := GF) G.atomicName 1 κ ⊣⊢
      lft_tok G.atomicName (1 : Qp).half κ ∗ lft_tok G.atomicName (1 : Qp).half κ :=
    fractional_half (Φ := fun q => lft_tok (GF := GF) G.atomicName q κ)
      (q := (1 : Qp)) (ioΦ := .in) (ioq := .in)
  icases halves.mp $$ Htok with ⟨Htok, Hframe⟩
  imod integer_share κ tid l (1 : Qp).half ⊤ hTop $$ HLft Hbor Htok with ⟨#Hshared, Htok⟩
  ihave Htok := halves.mpr $$ [$Htok $Hframe]
  ihave #Hincl := lft_intersect_incl_l (GF := GF) G.atomicName κ κ
  ihave #Hshort := integer_shr_mono κ (lft_intersect κ κ) tid l $$ Hincl Hshared
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName κ) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl hTop
    iapply Hend $$ Htok
  imod Hdeath with Hnext
  imodintro
  inext
  imod Hnext with #Hd
  imod Hreclaim $$ Hd with HP
  imodintro
  iexists κ
  iframe Hshort Hd HP

-- The second loan changes the stored fraction while the first is outstanding.
-- Closing the first against that new fraction still permits exact recovery.
private theorem integer_frac_two_loans (κ : Lft) (l : Location) (z : Int) (q : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ fracturedBorrow κ (fun r => mapstoVec l r [.lit (.int z)]) -∗
      lft_tok G.atomicName q κ ={E}=∗ lft_tok G.atomicName q κ := by
  let vs := [Value.lit (.int z)]
  letI : Fractional (fun r => mapstoVec (GF := GF) l r vs) := mapstoVec_fractional l vs
  iintro #HLft #Hfrac Htok
  have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Htok with ⟨Htok1, Htok2⟩
  imod frac_bor_acc κ (fun r => mapstoVec l r vs) q.half E hE $$ HLft Hfrac Htok1 with
    ⟨%_, Hcells1, Hclose1⟩
  imod frac_bor_acc κ (fun r => mapstoVec l r vs) q.half E hE $$ HLft Hfrac Htok2 with
    ⟨%_, Hcells2, Hclose2⟩
  imod Hclose1 $$ Hcells1 with Htok1
  imod Hclose2 $$ Hcells2 with Htok2
  imodintro
  iapply halves.mpr
  iframe Htok1 Htok2

private def offsetPath (base : Location) : Expr :=
  .binOp .offset (.lit (.loc base)) (.lit (.int 2))

private def readSecond (base : Location) (k : Value) (first : Expr) : Expr :=
  .letIn (.named "second") (.read .na1 (offsetPath base)) (.app k.toExpr [.var "second", first])

-- Extract past a frame and read the non-value path twice. The jump requires
-- both integer results, the same reference and frame, and the original lifetimes.
private theorem shared_int_reads (κ parent : Lft) (base : Location)
    (frame : TypeCtxEntry GF) (k : Value) :
    let L : LocalCtx := [(κ, [parent]), (parent, [])]
    let p := offsetPath base
    let ref := TypeCtxEntry.hasty p (shrIntOwnership κ)
    let ret : ContCtxEntry GF := ⟨k, L, 2, fun args =>
      [ref, .hasty args[0].toExpr integerOwnership, .hasty args[1].toExpr integerOwnership, frame]⟩
    (⊢ typedBody [] L [ret] [frame, ref]
      (.letIn (.named "first") (.read .na1 p) (readSecond base k (.var "first")))) := by
  let L : LocalCtx := [(κ, [parent]), (parent, [])]
  let p := offsetPath base
  let own := shrIntOwnership (GF := GF) κ
  let ref := TypeCtxEntry.hasty p own
  let ret : ContCtxEntry GF := ⟨k, L, 2, fun args =>
    [ref, .hasty args[0].toExpr integerOwnership, .hasty args[1].toExpr integerOwnership, frame]⟩
  change ⊢ typedBody [] L [ret] [frame, ref]
    (.letIn (.named "first") (.read .na1 p) (readSecond base k (.var "first")))
  have parentAlive : LocalLifetimeAlive (GF := GF) [] L parent :=
    lctx_lft_alive_local [] L parent [] (by simp [L]) (by simp)
  have alive : LocalLifetimeAlive (GF := GF) [] L κ := by
    apply lctx_lft_alive_local [] L κ [parent] (by simp [L])
    intro par mem
    have eq : par = parent := by simpa using mem
    exact eq ▸ parentAlive
  have closedSecond : (readSecond base k (.var "first")).Closed ["first"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["second", "first"]) (by simp)
    simpa [readSecond, offsetPath, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using kClosed
  have extract : TypeCtxExtractHasty [] L p own [frame, ref] [frame] :=
    tctx_extract_hasty_further [] L p own frame (tctx_extract_hasty_here_eq [] L p p own [] rfl)
  iapply type_deref_shr_int_extract [] L [ret] [frame, ref] [frame] κ alive p
    (.named "first") (readSecond base k (.var "first")) closedSecond extract
  iintro %first
  have fixed (v : Value) (name : String) (arg : Value) : v.toExpr.subst name arg.toExpr = v.toExpr :=
    subst_eq_self_of_closed _ name arg.toExpr v.closed (by simp)
  let tail := Expr.app k.toExpr [.var "second", first.toExpr]
  have bindFirst : Expr.substBinder (.named "first") first.toExpr (readSecond base k (.var "first")) =
      .letIn (.named "second") (.read .na1 p) tail := by
    simp [readSecond, tail, p, offsetPath, Expr.letIn, Expr.substBinder, Expr.subst,
      Expr.substEach, Binder.names, Binder.name?, fixed]
  isimp only [bindFirst]
  have closedTail : tail.Closed ["second"] := by
    have kClosed := closed_weaken _ k.closed (larger := ["second"]) (by simp)
    have firstClosed := closed_weaken _ first.closed (larger := ["second"]) (by simp)
    simp [tail, Expr.Closed, Expr.isClosed, Expr.areClosed, kClosed, firstClosed]
  let rest := [.hasty first.toExpr integerOwnership, frame]
  iapply type_deref_shr_int_extract [] L [ret] (ref :: rest) rest κ alive p
    (.named "second") tail closedTail (tctx_extract_hasty_here_eq [] L p p own rest rfl)
  iintro %second
  have bindSecond : Expr.substBinder (.named "second") second.toExpr tail =
      .app k.toExpr [second.toExpr, first.toExpr] := by
    simp [tail, Expr.substBinder, Expr.subst, Expr.substEach, fixed]
  isimp only [bindSecond]
  exact typed_body_jump [] [ret] ret #v[second, first] List.mem_cons_self

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
