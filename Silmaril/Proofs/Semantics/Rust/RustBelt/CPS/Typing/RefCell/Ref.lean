module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Ref.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Lifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed
open Iris Iris.BI Iris.OFE Iris.Std Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

theorem ref_own_size (α : Lft) (ty : PackedType GF) :
    OwnershipHasSize (refOwnership α ty) 2 := by
  intro tid vs
  unfold refOwnership
  split
  · exact pure_intro rfl
  · exact false_elim

private theorem invalid_ref_vector (α : Lft) (ty : PackedType GF) (tid : NaInvPoolName)
    (vs : List Value) (bad : ¬ ∃ v c : Location, vs = [.lit (.loc v), .lit (.loc c)]) :
    refOwnership α ty tid vs = iprop(False) := by
  unfold refOwnership
  split
  · exact (bad ⟨_, _, rfl⟩).elim
  · rfl

theorem ref_share (α : Lft) (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refOwnership α ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ refShared α ty κ tid l ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hborrow Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  have cells : ownedCells l (refOwnership α ty) tid =
      iprop(∃ vs, mapstoVec l 1 vs ∗ refOwnership α ty tid vs) := rfl
  isimp only [cells] at Hborrow
  imod bor_exists G.atomicName G.intersectionName κ
    (fun vs => iprop(mapstoVec l 1 vs ∗ refOwnership α ty tid vs)) E hE $$
    Hctx Hborrow with ⟨%vs, Hborrow⟩
  imod bor_sep G.atomicName G.intersectionName κ (mapstoVec l 1 vs)
    (refOwnership α ty tid vs) E hE $$ Hctx Hborrow with ⟨Hcells, Hguard⟩
  by_cases good : ∃ value count : Location, vs = [.lit (.loc value), .lit (.loc count)]
  · obtain ⟨value, count, rfl⟩ := good
    let fields (ν : Lft) (p : Qp) (γ : GName) (β : Lft) (original : PackedType GF) :=
      iprop(refView α ν β γ ty original tid value count ∗
        lft_tok G.atomicName p ν ∗ readerFragment γ ν p oneReader)
    have form : refOwnership α ty tid [.lit (.loc value), .lit (.loc count)] =
        iprop(∃ ν p γ β original, fields ν p γ β original) := rfl
    isimp only [form] at Hguard
    letI : Inhabited Lft := ⟨static⟩
    letI : Inhabited Qp := ⟨1⟩
    letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
    imod bor_exists G.atomicName G.intersectionName κ
      (fun ν => iprop(∃ p γ β original, fields ν p γ β original)) E hE $$
      Hctx Hguard with ⟨%ν, Hguard⟩
    imod bor_exists G.atomicName G.intersectionName κ
      (fun p => iprop(∃ γ β original, fields ν p γ β original)) E hE $$
      Hctx Hguard with ⟨%p, Hguard⟩
    imod bor_exists G.atomicName G.intersectionName κ
      (fun γ => iprop(∃ β original, fields ν p γ β original)) E hE $$
      Hctx Hguard with ⟨%γ, Hguard⟩
    imod bor_exists G.atomicName G.intersectionName κ
      (fun β => iprop(∃ original, fields ν p γ β original)) E hE $$
      Hctx Hguard with ⟨%β, Hguard⟩
    imod bor_exists G.atomicName G.intersectionName κ (fields ν p γ β) E hE $$
      Hctx Hguard with ⟨%original, Hguard⟩
    isimp only [fields] at Hguard
    let view := refView α ν β γ ty original tid value count
    let frag := readerFragment (GF := GF) γ ν p oneReader
    let tokens := fun r : Qp => lft_tok (GF := GF) G.atomicName
      ⟨p.val * r.val, Rat.mul_pos p.property r.property⟩ ν
    imod bor_sep G.atomicName G.intersectionName κ view iprop(lft_tok G.atomicName p ν ∗ frag)
      E hE $$ Hctx Hguard with ⟨Hview, Hrest⟩
    imod bor_persistent_tok G.atomicName G.intersectionName κ view q E hE $$
      Hctx Hview Htok with ⟨Hview, Htok⟩
    imod bor_sep G.atomicName G.intersectionName κ (lft_tok G.atomicName p ν) frag E hE $$
      Hctx Hrest with ⟨Hν, Hfrag⟩
    have full : tokens 1 = lft_tok G.atomicName p ν := by
      unfold tokens
      congr 1
      exact Subtype.ext (Rat.mul_one p.val)
    isimp only [← full] at Hν
    imod bor_fracture κ tokens E hE $$ HLft Hν with Hν
    have incl := frac_bor_lft_incl (GF := GF) κ ν p
    change ⊢ lftCtx -∗ fracturedBorrow κ tokens -∗ lft_incl G.atomicName κ ν at incl
    ihave #Hincl := incl $$ HLft Hν
    imod bor_na κ tid refcellRefN frag E hE $$ Hfrag with Hfrag
    imod bor_fracture κ (fun r => mapstoVec l r [.lit (.loc value), .lit (.loc count)]) E hE $$
      HLft Hcells with Hcells
    imodintro
    iframe Htok
    iunfold refShared
    iexists ν, p, γ, β, original, value, count
    isimp only [view, refView, later_sep] at Hview
    icases Hview with ⟨Hshare, Hback, Hinv⟩
    isimp only [frag] at Hfrag
    iframe Hincl Hcells Hshare Hback Hinv Hfrag
  · isimp only [invalid_ref_vector α ty tid vs good] at Hguard
    imod bor_persistent_tok G.atomicName G.intersectionName κ iprop(False) q E hE $$
      Hctx Hguard Htok with ⟨Hbad, _⟩
    imod Hbad with ⟨⟩

theorem ref_shared_shorten (α : Lft) (ty : PackedType GF) (κ κ' : Lft)
    (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ refShared α ty κ tid l -∗ refShared α ty κ' tid l := by
  iunfold refShared
  iintro #Hincl ⟨%ν, %q, %γ, %β, %original, %value, %count, Hν, Hcells, Hshr, Hback, Hinv, Hfrag⟩
  iexists ν, q, γ, β, original, value, count
  ihave Hν := lft_incl_trans G.atomicName κ' κ ν $$ Hincl Hν
  ihave Hcells := frac_bor_shorten κ' κ
    (fun r => mapstoVec (GF := GF) l r [.lit (.loc value), .lit (.loc count)]) $$ Hincl Hcells
  ihave Hfrag := na_bor_shorten κ' κ tid refcellRefN (readerFragment γ ν q oneReader) $$
    Hincl Hfrag
  iframe Hν Hcells Hshr Hback Hinv Hfrag

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
