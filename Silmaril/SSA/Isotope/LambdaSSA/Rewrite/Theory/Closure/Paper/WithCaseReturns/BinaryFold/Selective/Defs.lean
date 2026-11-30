module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Completion.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Defs

/-! # Merge the final pair of phases while retaining every preceding phase -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold

open CategoryTheory
open Paper.TypeCategory (ofType phaseType phaseFold sumMap)

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- A map from `n + 2` phases to `n + 1`. Every phase before the final
pair keeps its place. The final two go to the last target phase. -/
def foldLastIndex : (n : Nat) → Fin (n + 2) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, i => i.cases 0 (fun j => (foldLastIndex n j).succ)

/-- The exact-sum class map for `foldLastIndex`. -/
noncomputable def foldLast (A : τ) :
    (n : Nat) → (ofType (Φ := Φ) (phaseType A (n + 1)) ⟶ ofType (phaseType A n))
  | 0 => phaseFold A 1
  | n + 1 => sumMap A (foldLast A n)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold
