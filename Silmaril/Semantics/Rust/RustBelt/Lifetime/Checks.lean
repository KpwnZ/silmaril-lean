module

import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

omit [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))] [BoxG GF] in
private theorem incl_duplicate (γa : GName) (κ : Lft) :
    ⊢ lft_incl (GF := GF) γa κ (lft_intersect κ κ) := by
  unfold lft_incl
  iintro !>
  isplitl []
  · iintro %q Htok
    have split : lft_tok (GF := GF) γa q κ ⊣⊢ lft_tok γa q.half κ ∗ lft_tok γa q.half κ :=
      fractional_half (Φ := fun p => lft_tok γa p κ) (q := q) (ioΦ := .in) (ioq := .in)
    imodintro
    iexists q.half
    isplitl [Htok]
    · iapply (split.trans (lft_tok_sep γa q.half κ κ)).mp $$ Htok
    · iintro Htok
      imodintro
      iapply (split.trans (lft_tok_sep γa q.half κ κ)).mpr $$ Htok
  · iintro Hd
    icases (lft_dead_or γa κ κ).mpr $$ Hd with (Hd | Hd) <;> imodintro <;> iexact Hd

-- Lend a half-token, close, then use the recovered half-token to reopen.
example (γa γ : GName) (κ : Lft) (P : IProp GF) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ bor γa γ (lft_intersect κ κ) P -∗
      lft_tok γa 1 κ ={E}=∗ bor γa γ κ P ∗ lft_tok γa 1 κ := by
  iintro #Hctx Hbor Htok
  have split : lft_tok (GF := GF) γa 1 κ ⊣⊢
      lft_tok γa (1 : Qp).half κ ∗ lft_tok γa (1 : Qp).half κ :=
    fractional_half (Φ := fun p => lft_tok γa p κ) (q := 1) (ioΦ := .in) (ioq := .in)
  icases split.mp $$ Htok with ⟨Htok, Hframe⟩
  ihave #Hincl := incl_duplicate γa κ
  ihave Hbor := bor_shorten γa γ κ (lft_intersect κ κ) P $$ Hincl Hbor
  imod bor_acc γa γ κ P (1 : Qp).half E hE $$ Hctx Hbor Htok with ⟨HP, Hclose⟩
  imod Hclose $$ HP with ⟨Hbor, Htok⟩
  imod bor_acc γa γ κ P (1 : Qp).half E hE $$ Hctx Hbor Htok with ⟨HP, Hclose⟩
  imod Hclose $$ HP with ⟨Hbor, Htok⟩
  imodintro
  iframe Hbor
  iapply split.mpr
  iframe Htok Hframe

end Silmaril.Semantics.Rust.RustBelt.Lifetime
