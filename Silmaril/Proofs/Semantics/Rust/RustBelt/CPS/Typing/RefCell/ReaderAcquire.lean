module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderState
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.ReaderRelease

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed
open Iris Iris.BI Iris.OFE Iris.ORA Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

private theorem reader_half_valid : ✓ (1 : Qp).half := by
  apply Qp.valid_iff.mpr
  have halves := congrArg Subtype.val (Qp.half_add_half (1 : Qp))
  have positive := (1 : Qp).half.property
  change (1 : Qp).half.val + (1 : Qp).half.val = (1 : Rat) at halves
  grind

/-- Once the heap count has changed from zero to one, create the backing
reader lifetime and distribute its token between the first guard and the
invariant. The outstanding fraction at the backing lifetime is returned. -/
theorem refcell_reader_start (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β : Lft) (ty : PackedType GF) (p : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ mapsto l 1 (.lit (.int 1)) -∗ countAuthority γ none -∗ refcellPayload β tid l ty -∗
      lft_tok G.atomicName p β ={E}=∗ ∃ ν : Lft, refcellInvariant tid l γ β ty ∗
        sharedReaderLoan tid l γ β ν ty (1 : Qp).half ∗ lft_tok G.atomicName p β := by
  iintro #HLft Hcount Hauth Hpayload Hβ
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName E hE $$ Hctx with ⟨%a, Hν, #Hend⟩
  let ν : Lft := {a}
  let half : Qp := (1 : Qp).half
  imod count_reader_start γ ν half reader_half_valid $$ Hauth with ⟨Hauth, Hfrag⟩
  have halves := (lft_tok_fractional (GF := GF) G.atomicName ν).fractional half half
  rw [show half + half = 1 from Qp.half_add_half 1] at halves
  icases halves.mp $$ Hν with ⟨Hloan, Hν⟩
  iunfold refcellPayload at Hpayload
  ihave #Hincl := lft_intersect_incl_l (GF := GF) G.atomicName β ν
  have short := rebor G.atomicName G.intersectionName β (lft_intersect β ν)
    (ownedCells (l.shift 1) ty.own tid) (↑lftN : CoPset) LawfulSet.subset_refl
  ihave Hshort := short $$ Hctx Hincl Hpayload
  imod fupd_mask_mono hE $$ Hshort with ⟨Hshort, Hrestore⟩
  icases lft_intersect_acc G.atomicName β ν p half $$ Hβ Hν with ⟨%r, Htok, Hsplit⟩
  imod Packed.share ty (lft_intersect β ν) tid (l.shift 1) r E hE $$ HLft Hshort Htok with
    ⟨#Hshr, Htok⟩
  icases Hsplit $$ Htok with ⟨Hβ, Hν⟩
  imodintro
  iexists ν
  iframe Hβ
  isplitr [Hloan Hfrag]
  · iunfold refcellInvariant
    iexists (readingState ν half oneReader)
    isimp only [show stateCount (readingState ν half oneReader) = 1 from rfl]
    iframe Hcount Hauth
    iapply (reading_branch tid l β ν ty half oneReader).mpr
    isplitl [Hrestore]
    · iunfold refcellRestore
      iintro Hν
      imod Hend $$ Hν with Hnext
      imodintro
      inext
      imod Hnext with Hdead
      ihave Hdead := (lft_dead_or G.atomicName β ν).mp $$ [Hdead]
      · iright
        iexact Hdead
      iunfold refcellPayload
      iapply Hrestore $$ Hdead
    · isplitr [Hν]
      · iexact Hshr
      iexists half
      iframe Hν
      ipureintro
      exact Qp.half_add_half 1
  · iunfold sharedReaderLoan
    iframe Hshr Hloan Hfrag

/-- Extend an active reader state after the actual count increment. The new
guard takes half the previous reserve, and the old shared loan stays live. -/
theorem refcell_reader_add (tid : NaInvPoolName) (l : Location) (γ : GName)
    (β ν : Lft) (ty : PackedType GF) (q : Qp) (n : ReaderCount) (E : CoPset) :
    ⊢ mapsto l 1 (.lit (.int (stateCount (readingState ν q n) + 1))) -∗
      countAuthority γ (readingState ν q n) -∗ refcellBranch tid l β ty (readingState ν q n) ={E}=∗
      ∃ p : Qp, refcellInvariant tid l γ β ty ∗ sharedReaderLoan tid l γ β ν ty p := by
  iintro Hcount Hauth Hbranch
  icases (reading_branch tid l β ν ty q n).mp $$ Hbranch with ⟨Hrestore, #Hshr, %r, %full, Hν⟩
  have halves := (lft_tok_fractional (GF := GF) G.atomicName ν).fractional r.half r.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Hν with ⟨Hloan, Hν⟩
  have sum : (q + r.half) + r.half = 1 := by
    apply Subtype.ext
    change (q.val + r.half.val) + r.half.val = (1 : Rat)
    have restored := congrArg Subtype.val full
    have split := congrArg Subtype.val (Qp.half_add_half r)
    change q.val + r.val = (1 : Rat) at restored
    change r.half.val + r.half.val = r.val at split
    rw [Rat.add_assoc, split, restored]
  have valid : ✓ (q + r.half) := by
    apply Qp.valid_iff.mpr
    have total := congrArg Subtype.val sum
    have positive := r.half.property
    change (q.val + r.half.val) + r.half.val = (1 : Rat) at total
    change 0 < r.half.val at positive
    change q.val + r.half.val ≤ (1 : Rat)
    grind
  imod count_reader_add γ ν q r.half n valid $$ Hauth with ⟨Hauth, Hfrag⟩
  imodintro
  iexists r.half
  isplitr [Hloan Hfrag]
  · iunfold refcellInvariant
    iexists (readingState ν (q + r.half) (n + oneReader))
    have count : stateCount (readingState ν q n) + 1 =
        stateCount (readingState ν (q + r.half) (n + oneReader)) := by
      change (n.car.val : Int) + 1 = (↑(n.car.val + 1) : Int)
      omega
    isimp only [count] at Hcount
    iframe Hcount Hauth
    iapply (reading_branch tid l β ν ty (q + r.half) (n + oneReader)).mpr
    iframe Hrestore
    isplitr [Hν]
    · iexact Hshr
    iexists r.half
    iframe Hν
    ipureintro
    exact sum
  · iunfold sharedReaderLoan
    iframe Hshr Hloan Hfrag

theorem ref_from_reader_loan (α β ν : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (l : Location) (γ : GName) (q : Qp) :
    ⊢ lft_incl G.atomicName α β -∗ naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) -∗
      sharedReaderLoan tid l γ β ν ty q -∗
      refOwnership α ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] := by
  iunfold sharedReaderLoan, refOwnership, refView
  iintro #Hincl #Hinv ⟨Hshr, Hν, Hfrag⟩
  iexists ν, q, γ, β, ty
  iframe Hincl Hinv Hν Hfrag
  ihave #Hshort := lft_intersect_mono G.atomicName α β ν ν $$ Hincl []
  · iapply lft_incl_refl
  iapply Packed.shared_shorten ty (lft_intersect β ν) (lft_intersect α ν) tid (l.shift 1) $$
    Hshort Hshr

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
