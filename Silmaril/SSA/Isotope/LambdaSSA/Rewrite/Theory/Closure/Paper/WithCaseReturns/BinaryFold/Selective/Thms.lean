module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Selective.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryFoldSelective

/-! # Selective fold uniformity in the existing binary-fold quotient -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType phaseType phaseInj iterate)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

theorem phaseInj_foldLast (A : τ) (n : Nat) (i : Fin (n + 2)) :
    phaseInj (Φ := Φ) A (n + 1) i ≫ foldLast A n = phaseInj A n (foldLastIndex n i) :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryFoldSelective.fold_inj A n i

variable {ε : Type w} [HasEff Φ ε] (pe : ε)
local notation "X" => ofType (Φ := Φ)
local notation "F" => Paper.Extension.Singleton.projection (JoinedStep (τ := τ) (Φ := Φ) pe)

/-- Uniformity for a default-Paper square along the fold of the final two phases.
Block elimination retains every preceding phase, including any feedback
among those phases and the folded pair. -/
theorem foldLast_uniform (A : τ) (n : Nat) {Y : Paper.TypeCategory (τ := τ) Φ}
    (f : X (phaseType A (n + 1)) ⟶ Y ⨿ X (phaseType A (n + 1)))
    (g : X (phaseType A n) ⟶ Y ⨿ X (phaseType A n))
    (square : f ≫ coprod.map (𝟙 _) (foldLast A n) = foldLast A n ≫ g) :
    (F).map (iterate f) = (F).map (foldLast A n ≫ iterate g) :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.BinaryFoldSelective.uniform pe A n f g square

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold
