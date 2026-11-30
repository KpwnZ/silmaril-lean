module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fracture.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem frac_bor_lft_incl (κ κ' : Lft) (q : Qp) :
    ⊢ lftCtx -∗ fracturedBorrow κ
      (fun r => lft_tok G.atomicName ⟨q.val * r.val, Rat.mul_pos q.2 r.2⟩ κ') -∗
      lft_incl G.atomicName κ κ' := by
  let scale (r : Qp) : Qp := ⟨q.val * r.val, Rat.mul_pos q.2 r.2⟩
  let φ := fun r => lft_tok (GF := GF) G.atomicName (scale r) κ'
  letI : Fractional φ := ⟨by
    intro a b
    have sum : scale (a + b) = scale a + scale b := Subtype.ext (Rat.mul_add ..)
    change lft_tok G.atomicName (scale (a + b)) κ' ⊣⊢ iprop(φ a ∗ φ b)
    rw [sum]
    exact Fractional.fractional (Φ := fun r => lft_tok G.atomicName r κ') (scale a) (scale b)⟩
  iintro #HLft #Hbor
  iunfold lft_incl
  iintro !>
  isplitl []
  · iintro %f Htok
    imod frac_bor_acc κ φ f (↑lftN) LawfulSet.subset_refl $$ HLft Hbor Htok with
      ⟨%r, Htok, Hclose⟩
    isimp only [φ] at Htok Hclose
    imod Htok with Htok
    imodintro
    iexists scale r
    iframe Htok
    iintro Htok
    iapply Hclose
    iapply later_intro $$ Htok
  · iintro Hd
    imod frac_bor_atomic_acc κ φ (↑lftN) LawfulSet.subset_refl $$ HLft Hbor with
      (⟨%r, Htok, _⟩ | ⟨Hdead, Hclose⟩)
    · isimp only [φ] at Htok
      imod Htok with Htok
      icases lft_tok_dead G.atomicName (scale r) κ' $$ Htok Hd with ⟨⟩
    · imod Hclose with _
      imodintro
      iexact Hdead

private theorem alive_intersection (E : ExternalCtx) (L : LocalCtx) (κs : List Lft)
    (alive : ∀ κ ∈ κs, LocalLifetimeAlive (GF := GF) E L κ) :
    LocalLifetimeAlive (GF := GF) E L (κs.foldr lft_intersect static) := by
  induction κs with
  | nil =>
    intro F q hF
    iintro _ HL
    imodintro
    iexists q
    isplitr [HL]
    · isimp only [List.foldr_nil]
      iapply lft_tok_static
    · iintro _
      imodintro
      iexact HL
  | cons κ κs ih =>
    intro F q hF
    iintro #HE HL
    have split := local_ctx_half (GF := GF) q L
    icases split.mp $$ HL with ⟨HL1, HL2⟩
    imod alive κ List.mem_cons_self F q.half hF $$ HE HL1 with ⟨%q1, Hκ, Hclose1⟩
    imod ih (fun k hk => alive k (List.mem_cons_of_mem κ hk)) F q.half hF $$ HE HL2 with
      ⟨%q2, Hκs, Hclose2⟩
    imodintro
    let tail := κs.foldr lft_intersect static
    icases lft_intersect_acc (GF := GF) G.atomicName κ tail q1 q2 $$ Hκ Hκs with
      ⟨%p, Htok, Hsplit⟩
    isimp only [List.foldr_cons]
    iexists p
    iframe Htok
    iintro Htok
    icases Hsplit $$ Htok with ⟨Hκ, Hκs⟩
    imod Hclose1 $$ Hκ with HL1
    imod Hclose2 $$ Hκs with HL2
    imodintro
    iapply split.mpr $$ [$HL1 $HL2]

theorem call_lifetime_loan (E : ExternalCtx) (L : LocalCtx) (κs : List Lft)
    (alive : ∀ κ ∈ κs, LocalLifetimeAlive (GF := GF) E L κ) (qL : Qp) (F : CoPset)
    (hF : ↑lftN ⊆ F) :
    ⊢ externalCtx E -∗ localCtxAt qL L ={F}=∗
      ∃ q : Qp, lft_tok G.atomicName q (κs.foldr lft_intersect static) ∗ localCtxAt qL.half L ∗
        (lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗ localCtxAt qL.half L ={F}=∗
          localCtxAt qL L) := by
  iintro #HE HL
  have split := local_ctx_half (GF := GF) qL L
  icases split.mp $$ HL with ⟨HL1, HL2⟩
  imod alive_intersection E L κs alive F qL.half hF $$ HE HL1 with ⟨%q, Htok, Hclose⟩
  imodintro
  iexists q
  iframe Htok HL2
  iintro Htok HL2
  imod Hclose $$ Htok with HL1
  imodintro
  iapply split.mpr $$ [$HL1 $HL2]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
