module

import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- Create both lifetimes, use the shorter borrow, and reopen the original
borrow after ending only the extra constituent. -/
theorem rebor_end_and_restore (P : IProp GF) :
    ⊢ ▷ P ={↑lftN}[∅]▷=∗ ▷ P := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Hparent, _⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%b, Hextra, #Hend⟩
  let parent : Lft := {a}
  let extra : Lft := {b}
  let shorter := lft_intersect parent extra
  ihave #Hincl := lft_intersect_incl_l (GF := GF) γa parent extra
  imod bor_create γa γ parent P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hlong, _⟩
  imod rebor γa γ parent shorter P _ LawfulSet.subset_refl $$ Hctx Hincl Hlong with
    ⟨Hshort, Hrestore⟩
  have hsplit := lft_tok_sep (GF := GF) γa 1 parent extra
  ihave Htok := hsplit.mp $$ [$Hparent $Hextra]
  imod bor_acc γa γ shorter P 1 _ LawfulSet.subset_refl $$ Hctx Hshort Htok with ⟨HP, Hclose⟩
  imod Hclose $$ HP with ⟨_, Htok⟩
  icases hsplit.mpr $$ Htok with ⟨Hparent, Hextra⟩
  imod Hend $$ Hextra with Hnext
  imodintro
  inext
  imod Hnext with Hd
  ihave #Hdead : lft_dead γa shorter $$ [Hd]
  · iapply (lft_dead_or γa parent extra).mp
    iright
    iexact Hd
  imod Hrestore $$ Hdead with Hlong
  -- A new reborrow at this already-dead lifetime returns the index immediately.
  imod rebor γa γ parent shorter P _ LawfulSet.subset_refl $$ Hctx Hincl Hlong with
    ⟨_, Hrestore⟩
  imod Hrestore $$ Hdead with Hlong
  imod bor_acc γa γ parent P 1 _ LawfulSet.subset_refl $$ Hctx Hlong Hparent with ⟨HP, _⟩
  imodintro
  iexact HP

/-- At static, reborrow uses the static token to access the nested index. -/
theorem rebor_static_access (P : IProp GF) :
    ⊢ ▷ P ={↑lftN}=∗ ▷ P := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod bor_create γa γ static P _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hlong, _⟩
  imod rebor γa γ static static P _ LawfulSet.subset_refl $$ Hctx [] Hlong with ⟨Hshort, _⟩
  · iapply lft_incl_refl (GF := GF) γa static
  imod bor_acc γa γ static P 1 _ LawfulSet.subset_refl $$ Hctx Hshort [] with ⟨HP, _⟩
  · iapply lft_tok_static (GF := GF) γa 1
  imodintro
  iexact HP

end Silmaril.Semantics.Rust.RustBelt.Lifetime
