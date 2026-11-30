module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Selective.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Completion.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Coproducts.Projection.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Padding.Thms

/-! # Extend a checked uniformity square by a left block -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryFoldSelective

open Silmaril Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Region
open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType sumIso sumInl sumInr sumMap blockRoute blockStep sumInl_sumDesc sumInr_sumDesc
  sumDesc sumDesc_eta iterate phaseType phaseFold phaseInj phaseInj_base phaseInj_zero phaseInj_succ)
open Paper.WithCaseReturns.BinaryFold (JoinedStep foldLast foldLastIndex)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
local notation "X" => ofType (Φ := Φ)
local infixr:65 " ⊕ₜ " => Silmaril.coprod

set_option backward.isDefEq.respectTransparency false

private theorem inl_map (R : τ) {D E : τ} (h : X D ⟶ X E) :
    sumInl R D ≫ sumMap R h = sumInl R E :=
  sumInl_sumDesc _ _

private theorem inr_map (R : τ) {D E : τ} (h : X D ⟶ X E) :
    sumInr R D ≫ sumMap R h = h ≫ sumInr R E :=
  sumInr_sumDesc _ _

private noncomputable def split (R D Y : τ) :
    X Y ⨿ X (R ⊕ₜ D) ⟶ (X Y ⨿ X R) ⨿ X D :=
  coprod.desc (coprod.inl ≫ coprod.inl)
    (sumDesc (coprod.inr ≫ coprod.inl) coprod.inr)

private theorem split_route (R D Y : τ) :
    split (Φ := Φ) R D Y ≫ blockRoute R D Y = 𝟙 _ := by
  apply coprod.hom_ext
  · simp [split, blockRoute]
  · apply (cancel_epi (sumIso (Φ := Φ) R D).inv).mp
    apply coprod.hom_ext
    · simp [split, blockRoute, sumDesc, sumInl, Category.assoc]
    · simp [split, blockRoute, sumDesc, sumInr, Category.assoc]

private theorem split_naturality (R Y : τ) {D E : τ} (h : X D ⟶ X E) :
    coprod.map (𝟙 (X Y)) (sumMap R h) ≫ split R E Y =
      split R D Y ≫ coprod.map (𝟙 (X Y ⨿ X R)) h := by
  apply coprod.hom_ext
  · simp [split, Category.assoc]
  · simp only [split, coprod.inr_map_assoc, coprod.inr_desc_assoc, coprod.inr_desc]
    apply (cancel_epi (sumIso (Φ := Φ) R D).inv).mp
    apply coprod.hom_ext
    · rw [← Category.assoc coprod.inl, ← Category.assoc coprod.inl]
      change sumInl R D ≫ sumMap R h ≫ sumDesc (coprod.inr ≫ coprod.inl) coprod.inr =
        sumInl R D ≫ sumDesc (coprod.inr ≫ coprod.inl) coprod.inr ≫ _
      rw [reassoc_of% (inl_map R h), sumInl_sumDesc, reassoc_of% sumInl_sumDesc]
      simp
    · rw [← Category.assoc coprod.inr, ← Category.assoc coprod.inr]
      change sumInr R D ≫ sumMap R h ≫ sumDesc (coprod.inr ≫ coprod.inl) coprod.inr =
        sumInr R D ≫ sumDesc (coprod.inr ≫ coprod.inl) coprod.inr ≫ _
      rw [reassoc_of% (inr_map R h), reassoc_of% sumInr_sumDesc, sumInr_sumDesc]
      simp

private theorem split_step (R D Y : τ) (f : X (R ⊕ₜ D) ⟶ X Y ⨿ X (R ⊕ₜ D)) :
    blockStep R D (sumInl R D ≫ f ≫ split R D Y) (sumInr R D ≫ f ≫ split R D Y) = f := by
  change sumDesc ((sumInl R D ≫ f ≫ split R D Y) ≫ blockRoute R D Y)
    ((sumInr R D ≫ f ≫ split R D Y) ≫ blockRoute R D Y) = f
  simpa only [Category.assoc, split_route, Category.comp_id] using (sumDesc_eta f)

variable (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)
local notation "F" => Paper.Extension.Singleton.projection Seed

private theorem lift_square (R : τ) {D E Y : τ} (h : X D ⟶ X E)
    (f : X (R ⊕ₜ D) ⟶ X Y ⨿ X (R ⊕ₜ D)) (g : X (R ⊕ₜ E) ⟶ X Y ⨿ X (R ⊕ₜ E))
    (square : f ≫ coprod.map (𝟙 _) (sumMap R h) = sumMap R h ≫ g)
    (uniform : ∀ (c : X D ⟶ (X Y ⨿ X R) ⨿ X D) (c' : X E ⟶ (X Y ⨿ X R) ⨿ X E),
      c ≫ coprod.map (𝟙 _) h = h ≫ c' → (F).map (iterate c) = (F).map (h ≫ iterate c')) :
    (F).map (iterate f) = (F).map (sumMap R h ≫ iterate g) := by
  let r := sumInl R D ≫ f ≫ split R D Y
  let c := sumInr R D ≫ f ≫ split R D Y
  let r' := sumInl R E ≫ g ≫ split R E Y
  let c' := sumInr R E ≫ g ≫ split R E Y
  have row : r ≫ coprod.map (𝟙 _) h = r' := by
    dsimp only [r, r']
    simp only [Category.assoc, ← split_naturality, reassoc_of% square, reassoc_of% (inl_map R h)]
  have block : c ≫ coprod.map (𝟙 _) h = h ≫ c' := by
    dsimp only [c, c']
    simp only [Category.assoc, ← split_naturality, reassoc_of% square, reassoc_of% (inr_map R h)]
  have e := (Paper.Extension.Singleton.projection_right_block Seed R h r c r' c' row (uniform c c' block)).2.2
  rw [split_step, split_step] at e
  exact e

variable {ε : Type w} [HasEff Φ ε] (pe : ε)
local notation "P" => Paper.Extension.Singleton.projection (JoinedStep (τ := τ) (Φ := Φ) pe)

theorem uniform (A : τ) : ∀ (n : Nat) {Y : Paper.TypeCategory (τ := τ) Φ}
    (f : X (phaseType A (n + 1)) ⟶ Y ⨿ X (phaseType A (n + 1)))
    (g : X (phaseType A n) ⟶ Y ⨿ X (phaseType A n)),
    f ≫ coprod.map (𝟙 _) (foldLast A n) = foldLast A n ≫ g →
    (P).map (iterate f) = (P).map (foldLast A n ≫ iterate g)
  | 0, _, f, g, sq => Paper.WithCaseReturns.BinaryFold.phase_fold_uniform pe f g sq
  | n + 1, _, f, g, sq =>
    lift_square (JoinedStep pe) A (foldLast A n) f g sq (uniform A n)

theorem fold_inj (A : τ) : ∀ (n : Nat) (i : Fin (n + 2)),
    phaseInj (Φ := Φ) A (n + 1) i ≫ foldLast A n = phaseInj A n (foldLastIndex n i)
  | 0, i => by
    change phaseInj A 1 i ≫ phaseFold A 1 = phaseInj A 0 0
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [phaseInj_zero, phaseInj_base]
      exact sumInl_sumDesc (𝟙 (X A)) (𝟙 (X A))
    · rw [phaseInj_succ, Fin.eq_zero j, phaseInj_base, Category.id_comp]
      exact sumInr_sumDesc (𝟙 (X A)) (𝟙 (X A))
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [phaseInj_zero]
      change sumInl A (phaseType A (n + 1)) ≫ sumMap A (foldLast A n) = phaseInj A (n + 1) 0
      rw [inl_map, phaseInj_zero]
    · rw [phaseInj_succ]
      change (phaseInj A (n + 1) j ≫ sumInr A (phaseType A (n + 1))) ≫ sumMap A (foldLast A n) =
        phaseInj A (n + 1) (foldLastIndex n j).succ
      rw [Category.assoc, inr_map, ← Category.assoc, fold_inj A n, phaseInj_succ]

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryFoldSelective
