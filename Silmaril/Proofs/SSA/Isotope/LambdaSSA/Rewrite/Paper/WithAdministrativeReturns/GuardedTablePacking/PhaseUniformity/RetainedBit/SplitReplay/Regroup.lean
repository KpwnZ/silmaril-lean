module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory
open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K n : Nat}

local notation "Obj" => ofType (τ := Ty Empty) (Φ := Instr)
abbrev U : Ty Empty := Ty.unit
abbrev Old (K : Nat) := packedExitType (Bits (K+1))
abbrev New (K : Nat) := packedExitType (Units (count K))

/-- The positional injection into a packed label list. -/
noncomputable abbrev tag (R : Fin n → Ty Empty) (i : Fin n) :
    Obj (R i) ⟶ Obj (packedExitType (List.ofFn R)) :=
  ofRegion (tagAt_typed (SSA.FiniteSum.at_ofFn R i))

noncomputable abbrev bitTag (i : Fin (K+1)) : Obj Bit ⟶ Obj (Old K) :=
  tag (fun _ => Bit) i

noncomputable abbrev unitTag (s : State K) : Obj U ⟶ Obj (New K) :=
  tag (fun _ => U) (residualIndex s)

noncomputable def injectBit : Bool → (Obj U ⟶ Obj Bit)
  | false => sumInl U U
  | true => sumInr U U

theorem tag_ext (R : Fin n → Ty Empty) {Z : Paper.TypeCategory (τ := Ty Empty) Instr}
    {f g : Obj (packedExitType (List.ofFn R)) ⟶ Z}
    (h : ∀ i, tag R i ≫ f = tag R i ≫ g) : f = g := by
  apply tags_ext
  intro j A hj
  have lt : j < n := by simpa only [List.length_ofFn] using (List.getElem?_eq_some_iff.1 hj).1
  let i : Fin n := ⟨j,lt⟩
  have eq : A = R i := Option.some.inj (hj.symm.trans (SSA.FiniteSum.at_ofFn R i))
  subst A
  exact h i

theorem bit_ext {Z : Ty Empty} {f g : Obj Bit ⟶ Obj Z}
    (h : ∀ b, injectBit b ≫ f = injectBit b ≫ g) : f = g := by
  exact (sumDesc_eta f).symm.trans ((congrArg₂ sumDesc (h false) (h true)).trans (sumDesc_eta g))

/-- Assemble the component arrows out of the exact positional sum. -/
noncomputable def tagDesc : (L : LCtx (Ty Empty)) → {Y : Ty Empty} →
    (∀ ⦃i A⦄, At L i A → (Obj A ⟶ Obj Y)) → (Obj (packedExitType L) ⟶ Obj Y)
  | [], _, _ => (emptyIsInitial (Φ := Instr)).to _
  | A :: L, _, f => sumDesc (f (i := 0) (A := A) rfl) (tagDesc L (fun i B h => f (i := i+1) (A := B) h))

theorem tag_tagDesc : ∀ (L : LCtx (Ty Empty)) {Y : Ty Empty}
    (f : ∀ ⦃i A⦄, At L i A → (Obj A ⟶ Obj Y)) {i A} (h : At L i A),
    ofRegion (tagAt_typed h) ≫ tagDesc L f = f h
  | [], _, _, _, _, h => by simp [At] at h
  | B :: L, _, f, 0, A, h => by
    obtain rfl : B = A := Option.some.inj h
    rw [tagDesc, tag_head]
    exact sumInl_sumDesc _ _
  | B :: L, _, f, i+1, A, h => by
    rw [tagDesc, tag_tail (A := B) (show At L i A from h)]
    calc
      _ = ofRegion (tagAt_typed (show At L i A from h)) ≫
          (sumInr B (packedExitType L) ≫ sumDesc (f (i := 0) (A := B) rfl)
            (tagDesc L (fun j C hj => f (i := j+1) (A := C) hj))) := Category.assoc _ _ _
      _ = _ := (congrArg (ofRegion (tagAt_typed (show At L i A from h)) ≫ ·) (sumInr_sumDesc _ _)).trans
        (tag_tagDesc L (fun j C hj => f (i := j+1) (A := C) hj) (show At L i A from h))

noncomputable def desc (R : Fin n → Ty Empty) {Y : Ty Empty}
    (f : ∀ i, (Obj (R i) ⟶ Obj Y)) : Obj (packedExitType (List.ofFn R)) ⟶ Obj Y :=
  tagDesc (List.ofFn R) (fun i A h => by
    have lt : i < n := by simpa only [List.length_ofFn] using (List.getElem?_eq_some_iff.1 h).1
    let j : Fin n := ⟨i,lt⟩
    have eq : A = R j := Option.some.inj (h.symm.trans (SSA.FiniteSum.at_ofFn R j))
    exact eq.symm ▸ f j)

private theorem tag_desc (R : Fin n → Ty Empty) {Y : Ty Empty}
    (f : ∀ i, (Obj (R i) ⟶ Obj Y)) (j : Fin n) :
    tag R j ≫ desc R f = f j := by
  exact (tag_tagDesc (List.ofFn R) _ (SSA.FiniteSum.at_ofFn R j)).trans (by rfl)

noncomputable def regroup (K : Nat) : Obj (Old K) ⟶ Obj (New K) :=
  desc (fun _ : Fin (K+1) => Bit) (fun j => sumDesc (unitTag (j,false)) (unitTag (j,true)))

noncomputable def ungroup (K : Nat) : Obj (New K) ⟶ Obj (Old K) :=
  desc (fun _ : Fin (count K) => U) (fun i => injectBit (residualState i).2 ≫ bitTag (residualState i).1)

theorem bit_regroup (j : Fin (K+1)) :
    bitTag j ≫ regroup K = sumDesc (unitTag (j,false)) (unitTag (j,true)) := tag_desc _ _ _

theorem constructor_regroup (s : State K) :
    injectBit s.2 ≫ bitTag s.1 ≫ regroup K = unitTag s := by
  rw [bit_regroup]
  rcases s with ⟨i,b⟩
  cases b
  · exact sumInl_sumDesc _ _
  · exact sumInr_sumDesc _ _

theorem constructor_ungroup (s : State K) :
    unitTag s ≫ ungroup K = injectBit s.2 ≫ bitTag s.1 := by
  unfold ungroup
  rw [tag_desc, residualState_index]

theorem regroup_ungroup (K : Nat) : regroup K ≫ ungroup K = 𝟙 _ := by
  apply tag_ext (fun _ : Fin (K+1) => Bit)
  intro i
  apply bit_ext
  intro b
  calc
    _ = (injectBit b ≫ bitTag i ≫ regroup K) ≫ ungroup K := by simp only [Category.assoc]
    _ = injectBit b ≫ bitTag i := (congrArg (· ≫ ungroup K) (constructor_regroup (i,b))).trans
      (constructor_ungroup (i,b))
    _ = _ := by rw [Category.comp_id]

theorem ungroup_regroup (K : Nat) : ungroup K ≫ regroup K = 𝟙 _ := by
  apply tag_ext (fun _ : Fin (count K) => U)
  intro i
  have h : tag (fun _ : Fin (count K) => U) i = unitTag (residualState i) := congrArg (tag (fun _ : Fin (count K) => U)) (residualIndex_state i).symm
  rw [h, ← Category.assoc, constructor_ungroup, Category.assoc, constructor_regroup, Category.comp_id]

noncomputable def iso (K : Nat) : Obj (Old K) ≅ Obj (New K) :=
  ⟨regroup K, ungroup K, regroup_ungroup K, ungroup_regroup K⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay
