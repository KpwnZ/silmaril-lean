module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.Composite.Completion.Thms
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Finite class maps on the tags of the written headers -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open CategoryTheory CategoryTheory.Limits
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.TypeCategory
  (ofType ofRegion iterate sumDesc sumDesc_eta sumInl sumInr sumInl_sumDesc sumInr_sumDesc sumDesc_comp ofRegion_id iterate_uniformity_ofBranchValue
   phaseType phaseInj phaseInj_base phaseInj_zero phaseInj_succ phaseFold classFold phaseInj_classFold)

set_option backward.isDefEq.respectTransparency false

local notation "Obj" => ofType (τ := Ty Empty) (Φ := signature.Instr)
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := signature.Instr) false

variable {K L : Nat}

/-- The inclusion of one Bit header into its packed state. -/
noncomputable abbrev tag (i : Fin (K+1)) : Obj Bit ⟶ Obj (BitTags K) := ofRegion (bitTag_typed i)

private noncomputable def tagDesc (T : Paper.TypeCategory (τ := Ty Empty) signature.Instr) :
    (bs : LCtx (Ty Empty)) → (∀ ⦃i A⦄, At bs i A → (Obj A ⟶ T)) →
      (Obj (packedExitType bs) ⟶ T)
  | [], _ => (Paper.TypeCategory.emptyIsInitial (Φ := signature.Instr)).to T
  | _ :: bs, legs =>
    sumDesc (legs (i := 0) rfl) (tagDesc T bs (fun i _ h => legs (i := i+1) h))

private theorem tag_desc_at (T : Paper.TypeCategory (τ := Ty Empty) signature.Instr) :
    ∀ (bs : LCtx (Ty Empty)) (legs : ∀ ⦃i A⦄, At bs i A → (Obj A ⟶ T)) {i A} (h : At bs i A),
      ofRegion (tagAt_typed h) ≫ tagDesc T bs legs = legs h
  | [], _, _, _, h => by simp [At] at h
  | X :: bs, legs, 0, A, h => by
    obtain rfl := Option.some.inj h
    rw [tag_head, tagDesc, sumInl_sumDesc]
  | X :: bs, legs, i+1, A, h => by
    rw [tag_tail (show At bs i A from h), tagDesc, Category.assoc, sumInr_sumDesc]
    exact tag_desc_at T bs (fun j _ h => legs (i := j+1) h) h

private noncomputable def bitDesc {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr}
    (legs : Fin (K+1) → (Obj Bit ⟶ T)) : Obj (BitTags K) ⟶ T :=
  tagDesc T (Bits (K+1)) fun i _ h =>
    eqToHom (congrArg (ofType (Φ := signature.Instr)) (eq_of_atBit h)) ≫ legs ⟨i, lt_of_atBit h⟩

private theorem bit_desc_at {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr}
    (legs : Fin (K+1) → (Obj Bit ⟶ T)) (i : Fin (K+1)) : tag i ≫ bitDesc legs = legs i := by
  unfold bitDesc
  rw [tag_desc_at _ _ _ (atBit i)]
  simp

theorem bit_ext {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr} {f g : Obj (BitTags K) ⟶ T}
    (h : ∀ i, tag i ≫ f = tag i ≫ g) : f = g := by
  apply tags_ext _
  intro i A hi
  obtain rfl := eq_of_atBit hi
  exact h ⟨i, lt_of_atBit hi⟩

noncomputable def tagMap (f : Fin (K+1) → Fin (L+1)) : Obj (BitTags K) ⟶ Obj (BitTags L) :=
  bitDesc (fun i => tag (f i))

theorem tag_map_at (f : Fin (K+1) → Fin (L+1)) (i : Fin (K+1)) :
    tag i ≫ tagMap f = tag (f i) := bit_desc_at _ _

private noncomputable def phaseDesc {T : Ty Empty} :
    (k : Nat) → (Fin (k+1) → (Obj Bit ⟶ Obj T)) → (Obj (phaseType Bit k) ⟶ Obj T)
  | 0, legs => legs 0
  | k+1, legs => sumDesc (legs 0) (phaseDesc k (legs ∘ Fin.succ))

private theorem phase_desc_at {T : Ty Empty} :
    ∀ (k : Nat) (legs : Fin (k+1) → (Obj Bit ⟶ Obj T)) (i : Fin (k+1)),
      phaseInj Bit k i ≫ phaseDesc k legs = legs i
  | 0, legs, i => by rw [Fin.eq_zero i, phaseInj_base, Category.id_comp]; rfl
  | k+1, legs, i => by
    apply Fin.cases (motive := fun i => phaseInj Bit (k+1) i ≫ phaseDesc (k+1) legs = legs i) _ _ i
    · rw [phaseInj_zero, phaseDesc, sumInl_sumDesc]
    · intro j
      rw [phaseInj_succ, phaseDesc, Category.assoc, sumInr_sumDesc]
      exact phase_desc_at k _ j

private theorem phase_ext {T : Ty Empty} :
    ∀ k {f g : Obj (phaseType Bit k) ⟶ Obj T},
      (∀ i, phaseInj Bit k i ≫ f = phaseInj Bit k i ≫ g) → f = g
  | 0, _, _, h => by simpa only [phaseInj_base, Category.id_comp] using h 0
  | k+1, f, g, h => by
    have head := h 0
    rw [phaseInj_zero] at head
    have tail := phase_ext k (f := sumInr Bit (phaseType Bit k) ≫ f)
      (g := sumInr Bit (phaseType Bit k) ≫ g) (fun i => by
        simpa only [phaseInj_succ, Category.assoc] using h i.succ)
    exact (sumDesc_eta f).symm.trans ((congrArg₂ sumDesc head tail).trans (sumDesc_eta g))

private noncomputable def phaseIso (k : Nat) : Obj (BitTags k) ≅ Obj (phaseType Bit k) where
  hom := bitDesc (phaseInj Bit k)
  inv := phaseDesc k tag
  hom_inv_id := by
    apply bit_ext
    intro i
    rw [← Category.assoc, bit_desc_at, phase_desc_at, Category.comp_id]
  inv_hom_id := by
    apply phase_ext k
    intro i
    rw [← Category.assoc, phase_desc_at, bit_desc_at, Category.comp_id]

private theorem phase_fold_at : ∀ k (i : Fin (k+1)), phaseInj (Φ := signature.Instr) Bit k i ≫ phaseFold Bit k = 𝟙 _
  | 0, i => by rw [Fin.eq_zero i, phaseInj_base]; rfl
  | k+1, i => by
    revert i
    refine Fin.cases ?_ (fun j => ?_)
    · rw [phaseInj_zero]
      exact sumInl_sumDesc (𝟙 (Obj Bit)) (phaseFold Bit k)
    · rw [phaseInj_succ, Category.assoc]
      change phaseInj Bit k j ≫ sumInr Bit (phaseType Bit k) ≫ sumDesc (𝟙 _) (phaseFold Bit k) = _
      rw [sumInr_sumDesc, phase_fold_at k j]

private theorem class_zero (f : Fin (K+1) → Fin (0+1)) :
    classFold (Φ := signature.Instr) Bit f = phaseFold Bit K := by
  apply phase_ext K
  intro i
  rw [phaseInj_classFold, Fin.eq_zero (f i), phaseInj_base, phase_fold_at]

theorem tag_uniform {Y : Ty Empty} (f : Fin (K+1) → Fin (L+1)) (surj : Function.Surjective f)
    (g : Obj (BitTags K) ⟶ Obj Y ⨿ Obj (BitTags K)) (h : Obj (BitTags L) ⟶ Obj Y ⨿ Obj (BitTags L))
    (square : g ≫ coprod.map (𝟙 _) (tagMap f) = tagMap f ≫ h) :
    (Proj).map (iterate g) = (Proj).map (tagMap f ≫ iterate h) := by
  have state : (phaseIso K).hom ≫ classFold Bit f ≫ (phaseIso L).inv = tagMap f := by
    apply bit_ext
    intro i
    rw [tag_map_at, ← Category.assoc]
    change (tag i ≫ bitDesc (phaseInj Bit K)) ≫ _ = _
    rw [bit_desc_at, ← Category.assoc, phaseInj_classFold]
    exact phase_desc_at L _ _
  have uniform : ∀ (f' : Obj (phaseType Bit K) ⟶ Obj Y ⨿ Obj (phaseType Bit K))
      (g' : Obj (phaseType Bit L) ⟶ Obj Y ⨿ Obj (phaseType Bit L)),
      f' ≫ coprod.map (𝟙 _) (classFold Bit f) = classFold Bit f ≫ g' →
      (Proj).map (iterate f') = (Proj).map (classFold Bit f ≫ iterate g') := by
    cases L with
    | zero =>
      rw [class_zero]
      exact WithPhaseUniformity.fold_uniform false K
    | succ n =>
      exact WithPhaseUniformity.class_fold_uniform false Bit f surj
  have lifted := WithPhaseUniformity.uniform_conj false (phaseIso K) (phaseIso L).symm
    (classFold Bit f) uniform g h (by rw [Iso.symm_hom, state]; exact square)
  rwa [Iso.symm_hom, state] at lifted

private theorem sum_ext {A B : Ty Empty} {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr}
    {f g : Obj (Silmaril.coprod A B) ⟶ T}
    (left : sumInl A B ≫ f = sumInl A B ≫ g) (right : sumInr A B ≫ f = sumInr A B ≫ g) : f = g :=
  (sumDesc_eta f).symm.trans ((congrArg₂ sumDesc left right).trans (sumDesc_eta g))

private def pos (K L : Nat) : Fin (L+1) ⊕ Fin (K+1) ≃ Fin (L+K+1+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private noncomputable def joinTag (K L : Nat) :
    Obj (BitTags (L+K+1)) ≅ Obj (Silmaril.coprod (BitTags L) (BitTags K)) where
  hom := bitDesc (fun i => ((pos K L).symm i).elim
    (fun j => tag j ≫ sumInl (BitTags L) (BitTags K))
    (fun j => tag j ≫ sumInr (BitTags L) (BitTags K)))
  inv := sumDesc (tagMap (fun j => pos K L (.inl j))) (tagMap (fun j => pos K L (.inr j)))
  hom_inv_id := by
    apply bit_ext
    intro i
    obtain ⟨j, rfl⟩ := (pos K L).surjective i
    cases j with
    | inl j =>
      rw [← Category.assoc, bit_desc_at, Equiv.symm_apply_apply]
      change (tag j ≫ _) ≫ _ = _
      rw [Category.assoc, sumInl_sumDesc, tag_map_at, Category.comp_id]
    | inr j =>
      rw [← Category.assoc, bit_desc_at, Equiv.symm_apply_apply]
      change (tag j ≫ _) ≫ _ = _
      rw [Category.assoc, sumInr_sumDesc, tag_map_at, Category.comp_id]
  inv_hom_id := by
    apply sum_ext
    · rw [← Category.assoc, sumInl_sumDesc, Category.comp_id]
      apply bit_ext
      intro i
      rw [← Category.assoc, tag_map_at, bit_desc_at, Equiv.symm_apply_apply]
      rfl
    · rw [← Category.assoc, sumInr_sumDesc, Category.comp_id]
      apply bit_ext
      intro i
      rw [← Category.assoc, tag_map_at, bit_desc_at, Equiv.symm_apply_apply]
      rfl

private theorem tags_join_fold (f : Fin (K+1) → Fin (L+1)) :
    (joinTag K L).inv ≫ tagMap (fun i => ((pos K L).symm i).elim id f) = sumDesc (𝟙 _) (tagMap f) := by
  apply sum_ext
  · change sumInl _ _ ≫ (sumDesc _ _ ≫ _) = _
    rw [← Category.assoc, sumInl_sumDesc, sumInl_sumDesc]
    apply bit_ext
    intro i
    rw [← Category.assoc, tag_map_at, tag_map_at, Equiv.symm_apply_apply, Category.comp_id]
  · change sumInr _ _ ≫ (sumDesc _ _ ≫ _) = _
    rw [← Category.assoc, sumInr_sumDesc, sumInr_sumDesc]
    apply bit_ext
    intro i
    rw [← Category.assoc, tag_map_at, tag_map_at, Equiv.symm_apply_apply, tag_map_at]

private theorem map_comp_id {Y A B C : Paper.TypeCategory (τ := Ty Empty) signature.Instr}
    (h : A ⟶ B) (k : B ⟶ C) :
    coprod.map (𝟙 Y) h ≫ coprod.map (𝟙 Y) k = coprod.map (𝟙 Y) (h ≫ k) := by
  apply coprod.hom_ext
  · simp only [coprod.inl_map_assoc, Category.id_comp, coprod.inl_map]
  · simp only [coprod.inr_map_assoc, coprod.inr_map, Category.assoc]

/-- Even a nonsurjective header map can be used. Add the target
dispatcher as a disjoint summand and fold a surjection from the sum.
The source enters only the original summand. -/
theorem tag_uniform_any {Y : Ty Empty} (f : Fin (K+1) → Fin (L+1))
    (g : Obj (BitTags K) ⟶ Obj Y ⨿ Obj (BitTags K)) (h : Obj (BitTags L) ⟶ Obj Y ⨿ Obj (BitTags L))
    (square : g ≫ coprod.map (𝟙 _) (tagMap f) = tagMap f ≫ h) :
    (Proj).map (iterate g) = (Proj).map (tagMap f ≫ iterate h) := by
  let i := sumInl (Φ := signature.Instr) (BitTags L) (BitTags K)
  let j := sumInr (Φ := signature.Instr) (BitTags L) (BitTags K)
  let full := sumDesc (h ≫ coprod.map (𝟙 (Obj Y)) i) (g ≫ coprod.map (𝟙 (Obj Y)) j)
  let fold := sumDesc (𝟙 _) (tagMap f)
  have left : i ≫ fold = 𝟙 _ := sumInl_sumDesc _ _
  have right : j ≫ fold = tagMap f := sumInr_sumDesc _ _
  have sim : full ≫ coprod.map (𝟙 _) fold = fold ≫ h := by
    apply sum_ext
    · rw [← Category.assoc, ← Category.assoc]
      change (i ≫ full) ≫ _ = (i ≫ fold) ≫ _
      rw [show i ≫ full = _ from sumInl_sumDesc _ _, left, Category.id_comp, Category.assoc, map_comp_id, left]
      simp
    · rw [← Category.assoc, ← Category.assoc]
      change (j ≫ full) ≫ _ = (j ≫ fold) ≫ _
      rw [show j ≫ full = _ from sumInr_sumDesc _ _, right, Category.assoc, map_comp_id, right]
      exact square
  let cls : Fin (L+K+1+1) → Fin (L+1) := fun k => ((pos K L).symm k).elim id f
  have onto : Function.Surjective cls := fun a => ⟨pos K L (.inl a), by simp [cls]⟩
  have transport : (joinTag K L).inv ≫ tagMap cls ≫ (Iso.refl (Obj (BitTags L))).hom = fold := by
    rw [Iso.refl_hom, Category.comp_id]
    exact tags_join_fold f
  have folded := WithPhaseUniformity.uniform_conj false (joinTag K L).symm (Iso.refl _) (tagMap cls)
    (tag_uniform cls onto) full h (by rw [Iso.symm_hom, transport]; exact sim)
  rw [Iso.symm_hom, transport] at folded
  have jLiteral : ofRegion (r := (.br 0 (.inr (.var 0)) : Region signature.Instr))
      (.br rfl (.inr (.var (i := 0) rfl)) :
        ValueBranches [BitTags K] _ [Silmaril.coprod (BitTags L) (BitTags K)]) = j := by
    rw [branch_inr_arrow (.var (i := 0) rfl), ofRegion_id, Category.id_comp]
  have entered : iterate g = j ≫ iterate full := by
    rw [← jLiteral]
    apply iterate_uniformity_ofBranchValue (.inr (.var (i := 0) rfl))
    rw [jLiteral]
    exact (sumInr_sumDesc _ _).symm
  rw [entered, (Proj).map_comp, folded, ← (Proj).map_comp, ← Category.assoc, right]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
