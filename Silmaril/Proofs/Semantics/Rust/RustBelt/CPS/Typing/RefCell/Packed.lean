module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Packed.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell.Access
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.NonAtomicBorrow.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.RefCell Packed
open Iris Iris.BI Iris.OFE Iris.ORA Iris.Algebra Auth Iris.Std Iris.ProgramLogic Lifetime
open Operational (Location)
open scoped PosCommMonoidLike

variable {GF : BundledGFunctors} [G : TypeG GF] [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

omit [ElemG GF (constOF RefCellGhost)] in
theorem refcell_own_size (ty : PackedType GF) :
    OwnershipHasSize (refcellOwnership ty) (ty.size + 1) := by
  intro tid vs
  unfold refcellOwnership
  split
  · rename_i payload
    iintro ⟨_, Hown⟩
    ihave %len := owned_size ty tid payload $$ Hown
    ipureintro
    exact congrArg (· + 1) len
  · exact false_elim

omit [ElemG GF (constOF RefCellGhost)] in
theorem refcell_cells (ty : PackedType GF) (tid : NaInvPoolName) (l : Location) :
    ownedCells l (refcellOwnership ty) tid ⊣⊢
      iprop(refcellCountAt (GF := GF) l ∗ ownedCells (l.shift 1) ty.own tid) := by
  constructor
  · iunfold ownedCells
    iintro ⟨%vs, Hcells, Hown⟩
    cases vs with
    | nil =>
      iunfold refcellOwnership at Hown
      iapply false_elim $$ Hown
    | cons v payload =>
      cases v with
      | recursive =>
        iunfold refcellOwnership at Hown
        iapply false_elim $$ Hown
      | lit literal =>
        cases literal with
        | poison =>
          iunfold refcellOwnership at Hown
          iapply false_elim $$ Hown
        | loc =>
          iunfold refcellOwnership at Hown
          iapply false_elim $$ Hown
        | int z =>
          iunfold mapstoVec at Hcells
          iunfold refcellOwnership at Hown
          icases Hcells with ⟨Hcount, Hcells⟩
          icases Hown with ⟨%bound, Hown⟩
          isplitl [Hcount]
          · iunfold refcellCountAt
            iexists z
            iframe Hcount
            ipureintro
            exact bound
          · iexists payload
            iframe Hcells Hown
  · iunfold refcellCountAt, ownedCells
    iintro ⟨⟨%z, Hcount, %bound⟩, ⟨%payload, Hcells, Hown⟩⟩
    iexists (.lit (.int z) :: payload)
    iunfold mapstoVec, refcellOwnership
    isplitl [Hcount Hcells]
    · iframe Hcount Hcells
    isplitl []
    · ipureintro
      exact bound
    iexact Hown

private theorem state_count_lower_bound (s : RefCellState) : -1 ≤ stateCount s := by
  cases s with
  | none => decide
  | some p =>
    rcases p with ⟨_, mode⟩
    cases mode with
    | inl => exact Int.le_refl _
    | invalid => exact Int.le_refl _
    | inr r =>
      change -1 ≤ (r.2.car.val : Int)
      omega

private theorem invariant_count (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) : (iprop(∃ γ : GName, refcellInvariant tid l γ κ ty) : IProp GF) ⊢
      refcellCountAt l := by
  iunfold refcellInvariant, refcellCountAt
  iintro ⟨%_, %s, Hcount, _, _⟩
  iexists (stateCount s)
  iframe Hcount
  ipureintro
  exact state_count_lower_bound s

omit G in
private theorem allocate_count (s : RefCellState) (valid : ✓ s) :
    ⊢ |==> ∃ γ : GName, countAuthority (GF := GF) γ s := by
  iunfold countAuthority
  iapply iOwn_alloc (F := constOF RefCellGhost) (● s)
  exact auth_valid.mpr valid

private theorem initialize_readers (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (n : ReaderCount) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ mapsto l 1 (.lit (.int n.car.val)) -∗ refcellPayload κ tid l ty -∗
      lft_tok G.atomicName q κ ={E}=∗
      (▷ ∃ γ : GName, refcellInvariant tid l γ κ ty) ∗ lft_tok G.atomicName q κ := by
  iintro #HLft Hcount Hpayload Hκ
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName E hE $$ Hctx with ⟨%a, Hν, #Hend⟩
  let ν : Lft := {a}
  let r : Qp := (1 : Qp).half
  let s := readingState ν r n
  have valid : ✓ s := by
    change ✓ toAgree (DiscreteO.mk ν) ∧ (✓ r ∧ True)
    refine ⟨Agree.toAgree_valid, Qp.valid_iff.mpr ?_, trivial⟩
    have halves := congrArg Subtype.val (Qp.half_add_half (1 : Qp))
    have positive := r.property
    change r.val + r.val = (1 : Rat) at halves
    change 0 < r.val at positive
    grind
  -- The inherited count installs authority only. No reader fragment is issued.
  imod allocate_count (GF := GF) s valid with ⟨%γ, Hauth⟩
  have halves := (lft_tok_fractional (GF := GF) G.atomicName ν).fractional r r
  rw [show r + r = 1 from Qp.half_add_half 1] at halves
  icases halves.mp $$ Hν with ⟨Hν, Hreserve⟩
  iunfold refcellPayload at Hpayload
  ihave #Hincl := lft_intersect_incl_l (GF := GF) G.atomicName κ ν
  have short := rebor G.atomicName G.intersectionName κ (lft_intersect κ ν)
    (ownedCells (l.shift 1) ty.own tid) (↑lftN : CoPset) LawfulSet.subset_refl
  ihave Hshort := short $$ Hctx Hincl Hpayload
  imod fupd_mask_mono hE $$ Hshort with ⟨Hshort, Hrestore⟩
  icases lft_intersect_acc G.atomicName κ ν q r $$ Hκ Hν with ⟨%p, Htok, Hsplit⟩
  imod Packed.share ty (lft_intersect κ ν) tid (l.shift 1) p E hE $$
    HLft Hshort Htok with ⟨Hshared, Htok⟩
  icases Hsplit $$ Htok with ⟨Hκ, _⟩
  imodintro
  iframe Hκ
  inext
  iunfold refcellInvariant
  iexists γ, s
  isimp only [show stateCount s = (n.car.val : Int) from rfl]
  iframe Hcount Hauth
  iunfold s, refcellBranch, readingState
  iexists ν
  isplitl []
  · ipureintro
    rfl
  isplitr [Hshared Hreserve]
  · iunfold refcellRestore
    iintro Hν
    imod Hend $$ Hν with Hnext
    imodintro
    inext
    imod Hnext with Hdead
    ihave Hdead := (lft_dead_or G.atomicName κ ν).mp $$ [Hdead]
    · iright
      iexact Hdead
    iunfold refcellPayload
    iapply Hrestore $$ Hdead
  · isplitr [Hreserve]
    · iexact Hshared
    iexists r
    iframe Hreserve
    ipureintro
    exact Qp.half_add_half 1

private theorem initialize_count (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ ▷ refcellCountAt l -∗ refcellPayload κ tid l ty -∗
      lft_tok G.atomicName q κ ={E}=∗
      (▷ ∃ γ : GName, refcellInvariant tid l γ κ ty) ∗ lft_tok G.atomicName q κ := by
  iunfold refcellCountAt
  iintro #HLft ⟨%z, Hcount, Hbound⟩ Hpayload Htok
  imod Hbound with %bound
  by_cases zero : z = 0
  · subst z
    imod CPS.Typing.RefCell.count_initialize (GF := GF) with ⟨%γ, Hauth⟩
    imodintro
    iframe Htok
    inext
    iunfold refcellInvariant
    iexists γ, (none : RefCellState)
    isimp only [stateCount, refcellBranch]
    iframe Hcount Hauth Hpayload
  by_cases positive : 0 < z
  · let n : ReaderCount := ⟨⟨z.toNat, by omega⟩⟩
    have eq : (n.car.val : Int) = z := Int.toNat_of_nonneg (by omega)
    isimp only [← eq] at Hcount
    iapply initialize_readers ty κ tid l n q E hE $$ HLft Hcount Hpayload Htok
  · have eq : z = -1 := by omega
    subst z
    -- The inherited writer flag has no matching guard to spend.
    imod allocate_count (GF := GF) (writingState static) ⟨Agree.toAgree_valid, trivial⟩ with ⟨%γ, Hauth⟩
    imodintro
    iframe Htok
    inext
    iunfold refcellInvariant
    iexists γ, (writingState static)
    isimp only [show stateCount (writingState static) = -1 from rfl]
    iframe Hcount Hauth
    iunfold refcellBranch, writingState
    iexists static
    isplitl []
    · ipureintro
      rfl
    isplitr []
    · iunfold refcellRestore
      iintro _
      iapply step_fupd_intro LawfulSet.empty_subset
      inext
      iexact Hpayload
    · itrivial

theorem refcell_share (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName) (l : Location)
    (q : Qp) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refcellOwnership ty) tid) -∗
      lft_tok G.atomicName q κ ={E}=∗ refcellShared ty κ tid l ∗ lft_tok G.atomicName q κ := by
  let P := ownedCells l (refcellOwnership ty) tid
  let Q := iprop(refcellCountAt (GF := GF) l ∗ ownedCells (l.shift 1) ty.own tid)
  let R := (iprop(∃ γ : GName, refcellInvariant tid l γ κ ty) : IProp GF)
  iintro #HLft Hborrow Htok
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod bor_acc_cons G.atomicName G.intersectionName κ P q E hE $$ Hctx Hborrow Htok with
    ⟨Hcells, Hclose⟩
  ihave Hlayout := later_mono (refcell_cells ty tid l).mp $$ Hcells
  imod Hclose $$ %Q [] Hlayout with ⟨Hborrow, Htok⟩
  · inext
    iintro Hlayout
    imodintro
    iapply later_mono (refcell_cells ty tid l).mpr $$ Hlayout
  imod bor_sep G.atomicName G.intersectionName κ (refcellCountAt l)
    (ownedCells (l.shift 1) ty.own tid) E hE $$ Hctx Hborrow with ⟨Hcount, Hpayload⟩
  -- Keep half the caller token live while the count borrow is open.
  have halves := (lft_tok_fractional (GF := GF) G.atomicName κ).fractional q.half q.half
  rw [Qp.half_add_half] at halves
  icases halves.mp $$ Htok with ⟨Htok, Hreserve⟩
  imod bor_acc_cons G.atomicName G.intersectionName κ (refcellCountAt l) q.half E hE $$
    Hctx Hcount Htok with ⟨Hcount, Hclose⟩
  ihave Hpayload : refcellPayload κ tid l ty $$ [Hpayload]
  · iunfold refcellPayload
    iexact Hpayload
  imod initialize_count ty κ tid l q.half E hE $$ HLft Hcount Hpayload Hreserve with ⟨Hinv, Hreserve⟩
  imod Hclose $$ %R [] Hinv with ⟨Hinv, Htok⟩
  · inext
    iintro Hinv
    imodintro
    iapply later_mono (invariant_count ty κ tid l) $$ Hinv
  letI : Inhabited GName := ⟨0⟩
  imod bor_exists G.atomicName G.intersectionName κ (fun γ => refcellInvariant tid l γ κ ty) E hE $$
    Hctx Hinv with ⟨%γ, Hinv⟩
  imod bor_na κ tid refcellInvN (refcellInvariant tid l γ κ ty) E hE $$ Hinv with Hview
  imodintro
  ihave Htok := halves.mpr $$ [$Htok $Hreserve]
  iframe Htok
  iunfold refcellShared
  iexists κ, γ
  iframe Hview
  iapply lft_incl_refl

theorem refcell_shorten (ty : PackedType GF) (κ κ' : Lft) (tid : NaInvPoolName) (l : Location) :
    ⊢ lft_incl G.atomicName κ' κ -∗ refcellShared ty κ tid l -∗ refcellShared ty κ' tid l := by
  iunfold refcellShared
  iintro Hincl ⟨%β, %γ, Hback, Hinv⟩
  iexists β, γ
  iframe Hinv
  iapply lft_incl_trans $$ Hincl Hback

omit [ElemG GF (constOF RefCellGhost)] in
theorem refcell_send_ownership (ty : PackedType GF) (send : Send ty)
    (tid tid' : NaInvPoolName) (vs : List Value) :
    refcellOwnership ty tid vs ⊢ refcellOwnership ty tid' vs := by
  unfold refcellOwnership
  split
  · rename_i payload
    iintro ⟨%bound, Hown⟩
    isplitl []
    · ipureintro
      exact bound
    iapply send tid tid' payload $$ Hown
  · exact false_elim

theorem refcell_shared_acc (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (E F : CoPset) (hE : ↑lftN ⊆ E)
    (hNE : ↑refcellInvN ⊆ E) (hNF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ refcellShared ty κ tid l -∗ lft_tok G.atomicName q κ -∗
      NonAtomicInvariant.own tid F ={E}=∗
      ∃ (β : Lft) (γ : GName), lft_incl G.atomicName κ β ∗
        naBorrow β tid refcellInvN (refcellInvariant tid l γ β ty) ∗
        ▷ refcellInvariant tid l γ β ty ∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ∗
        (▷ refcellInvariant tid l γ β ty -∗ NonAtomicInvariant.own tid (F \ ↑refcellInvN) ={E}=∗
          lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F) := by
  iunfold refcellShared
  iintro #HLft ⟨%β, %γ, #Hincl, #Hview⟩ Htok Hpool
  imod lft_incl_acc G.atomicName κ β q E hE $$ Hincl Htok with ⟨%r, Htok, Hreturn⟩
  imod na_bor_acc β tid refcellInvN (refcellInvariant tid l γ β ty) r E F hE hNE hNF $$
    HLft Hview Htok Hpool with ⟨Hinv, Hpool, Hclose⟩
  imodintro
  iexists β, γ
  iframe Hincl Hview Hinv Hpool
  iintro Hinv Hpool
  imod Hclose $$ Hinv Hpool with ⟨Htok, Hpool⟩
  imod Hreturn $$ Htok with Htok
  imodintro
  iframe Htok Hpool

theorem wp_refcell_acquire_shared_cases (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ refcellShared ty κ tid l -∗ lft_tok G.atomicName q κ -∗
      NonAtomicInvariant.own tid F -∗
      ((refmutOwnership κ ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] -∗
        lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗ WP success {{ post }}) ∧
      (lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }})) -∗
      WP (acquireCountThen l success busy) {{ post }} := by
  iintro #HLft #Hshared Htok Hpool Harms
  iapply fupd_wp
  imod refcell_shared_acc ty κ tid l q ⊤ F CoPset.subseteq_top CoPset.subseteq_top hF $$
    HLft Hshared Htok Hpool with ⟨%β, %γ, #Hincl, #Hview, Hinv, Hpool, Hclose⟩
  imodintro
  iapply wp_refcell_acquire_count_open tid l γ κ β ty q F success busy successClosed busyClosed post $$
    HLft Hinv Hpool Hclose [Harms]
  isplit
  · ihave Hyes := and_elim_l $$ Harms
    iintro %ν Hloan Htok Hpool
    ihave Hguard := refmut_from_exclusive_loan κ β ν tid l γ ty $$ Hincl Hview Hloan
    iapply Hyes $$ Hguard Htok Hpool
  · iapply and_elim_r $$ Harms

theorem wp_refcell_acquire_shared (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F)
    (success busy : Expr) (successClosed : success.Closed []) (busyClosed : busy.Closed [])
    (post : Value → IProp GF) :
    ⊢ lftCtx -∗ refcellShared ty κ tid l -∗ lft_tok G.atomicName q κ -∗
      NonAtomicInvariant.own tid F -∗
      (refmutOwnership κ ty tid [.lit (.loc (l.shift 1)), .lit (.loc l)] -∗
        lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗ WP success {{ post }}) -∗
      (lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗ WP busy {{ post }}) -∗
      WP (acquireCountThen l success busy) {{ post }} := by
  iintro #HLft #Hshared Htok Hpool Hyes Hno
  iapply wp_refcell_acquire_shared_cases ty κ tid l q F hF success busy successClosed busyClosed post $$
    HLft Hshared Htok Hpool [Hyes Hno]
  isplit
  · iexact Hyes
  · iexact Hno

theorem wp_refcell_acquire_release (ty : PackedType GF) (κ : Lft) (tid : NaInvPoolName)
    (l : Location) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ bor G.atomicName G.intersectionName κ (ownedCells l (refcellOwnership ty) tid) -∗
      lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗
      WP (refcellAcquireRelease l) {{ v, ⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
        refcellShared ty κ tid l ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F }} := by
  let ok := Expr.lit (.int 1)
  let busy := Expr.lit (.int 0)
  let post : Value → IProp GF := fun v => iprop(⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
    refcellShared ty κ tid l ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F)
  iintro #HLft Hborrow Htok Hpool
  iapply fupd_wp
  imod refcell_share ty κ tid l q ⊤ CoPset.subseteq_top $$ HLft Hborrow Htok with ⟨#Hshared, Htok⟩
  imodintro
  iunfold refcellAcquireRelease
  iapply wp_refcell_acquire_shared ty κ tid l q F hF (releaseCountThen l ok) busy rfl rfl post $$
    HLft Hshared Htok Hpool [] []
  · iintro Hguard Htok Hpool
    iapply wp_refmut_release_count κ ty tid (l.shift 1) l q F hF ok rfl post $$
      HLft Htok Hpool Hguard []
    iintro Htok Hpool
    iapply wp_value (show Language.IntoVal ok (.lit (.int 1)) from ⟨rfl⟩)
    iunfold post
    iframe Hshared Htok Hpool
    ipureintro
    exact Or.inr rfl
  · iintro Htok Hpool
    iapply wp_value (show Language.IntoVal busy (.lit (.int 0)) from ⟨rfl⟩)
    iunfold post
    iframe Hshared Htok Hpool
    ipureintro
    exact Or.inl rfl

theorem wp_refcell_bool_acquire_release (κ : Lft) (tid : NaInvPoolName) (l : Location) (z : Int)
    (bound : -1 ≤ z) (q : Qp) (F : CoPset) (hF : ↑refcellInvN ⊆ F) :
    ⊢ lftCtx -∗ ▷ mapstoVec l 1 [.lit (.int z), .lit (.int 0)] -∗
      lft_tok G.atomicName q κ -∗ NonAtomicInvariant.own tid F -∗
      WP (refcellAcquireRelease l) {{ v, ⌜v = .lit (.int 0) ∨ v = .lit (.int 1)⌝ ∗
        refcellShared boolPacked κ tid l ∗ lft_tok G.atomicName q κ ∗ NonAtomicInvariant.own tid F }} := by
  let P := ownedCells l (refcellOwnership (boolPacked (GF := GF))) tid
  iintro #HLft Hcells Htok Hpool
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  iapply fupd_wp
  imod bor_create G.atomicName G.intersectionName κ P ⊤ CoPset.subseteq_top $$
    Hctx [Hcells] with ⟨Hborrow, _⟩
  · inext
    iunfold P, ownedCells
    iexists [.lit (.int z), .lit (.int 0)]
    iframe Hcells
    iunfold refcellOwnership
    isplitl []
    · ipureintro
      exact bound
    isimp only [show (boolPacked (GF := GF)).own = boolOwnership from rfl, boolOwnership]
    ipureintro
    exact Or.inl trivial
  imodintro
  iapply wp_refcell_acquire_release boolPacked κ tid l q F hF $$ HLft Hborrow Htok Hpool

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RefCell
