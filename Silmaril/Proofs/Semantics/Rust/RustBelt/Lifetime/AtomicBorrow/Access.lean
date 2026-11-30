module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow.Defs
import Silmaril.Semantics.Rust.RustBelt.Lifetime.IndexedAccess

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.BI

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

theorem diff_twice (E F : CoPset) : (E \ F) \ F = E \ F := by
  ext a
  simp [LawfulSet.mem_diff, and_assoc]

omit [ElemG GF (constOF (Auth AtomicMap))] [BoxG GF] in
private theorem restore_lifetime_index (γ : GName) (backing : Lft) (i : SliceName) (r : Qp)
    (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ inv lftN iprop(∃ s : Qp, indexed_borrow_own (GF := GF) γ backing i s .stored) -∗
      indexed_borrow_own γ backing i r .stored ={E}=∗ True := by
  iintro #Hinv Hidx
  imod inv_acc hE $$ Hinv with ⟨>⟨%s, Hreserve⟩, Hclose⟩
  iapply Hclose
  inext
  iexists (r + s)
  iapply (indexed_stored_fractional γ backing i r s).mpr
  iframe Hidx Hreserve

variable [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]

theorem at_bor_acc (γa γ : GName) (κ : Lft) (N : Namespace) (P : IProp GF) (E : CoPset)
    (hE : ↑lftN ⊆ E) (hN : ↑N ⊆ E) :
    ⊢ recursive_lifetime_ctx γa γ -∗ at_bor γa γ κ N P ={E,(E \ ↑N) \ ↑lftN}=∗
      (▷ P ∗ (▷ P ={(E \ ↑N) \ ↑lftN,E}=∗ True)) ∨
      (lft_dead γa κ ∗ |={(E \ ↑N) \ ↑lftN,E}=> True) := by
  iunfold at_bor
  iintro #Hctx ⟨%backing, %i, #Hdesc, (⟨%disjoint, #Hinv⟩ | ⟨%same, #Hinv⟩)⟩
  · have hRest : (↑lftN : CoPset) ⊆ E \ ↑N := by
      intro p hp
      exact LawfulSet.mem_diff.mpr ⟨hE p hp, fun hn => disjoint p ⟨hn, hp⟩⟩
    imod inv_acc hN $$ Hinv with ⟨>Hidx, Hclose⟩
    imod idx_bor_atomic_acc γa γ κ backing i P 1 (E \ ↑N) hRest $$ Hctx Hdesc Hidx with
      (⟨HP, Hfill⟩ | ⟨Hd, Hrestore⟩)
    · imodintro
      ileft
      iframe HP
      iintro HP
      imod Hfill $$ HP with Hidx
      iapply Hclose
      inext
      iexact Hidx
    · imodintro
      iright
      iframe Hd
      imod Hrestore with Hidx
      iapply Hclose
      inext
      iexact Hidx
  · subst N
    rw [diff_twice E (↑lftN : CoPset)]
    imod inv_acc hE $$ Hinv with ⟨>⟨%r, Hidx⟩, Hclose⟩
    have halves := indexed_stored_fractional (GF := GF) γ backing i r.half r.half
    rw [Qp.half_add_half] at halves
    icases halves.mp $$ Hidx with ⟨Hidx, Hreserve⟩
    imod Hclose $$ [Hreserve] with _
    · inext
      iexists r.half
      iexact Hreserve
    imod idx_bor_atomic_acc γa γ κ backing i P r.half E hE $$ Hctx Hdesc Hidx with
      (⟨HP, Hfill⟩ | ⟨Hd, Hrestore⟩)
    · imodintro
      ileft
      iframe HP
      iintro HP
      imod Hfill $$ HP with Hidx
      iapply restore_lifetime_index γ backing i r.half E hE $$ Hinv Hidx
    · imodintro
      iright
      iframe Hd
      imod Hrestore with Hidx
      iapply restore_lifetime_index γ backing i r.half E hE $$ Hinv Hidx

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.AtomicBorrow
