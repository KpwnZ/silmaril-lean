module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.BoundSimulation.OrdinarySquare.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PositionalRounds

/-! # Regrouping a literal positional feedback row

Both loops have one local label and preserve the ordered outward list.
The only quotient-specific law comes from the existing binary-fold seed.
Output packing is a syntactic retraction.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold

open Paper.BoundSimulation (thenLocal)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε) {A : τ} {L : LCtx τ}

/-- Group two rounds, leaving first-round outward exits in place and
running the second row only with the first round's feedback payload. -/
theorem regroup_feedback {p : Region Φ} (hp : ValueBranches [A] p (A :: L)) :
    Eqv pe [A] (feedbackRegion [A] (fun _ => thenLocal p p) 0)
      (feedbackRegion [A] (fun _ => p) 0) L :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PositionalRounds.grouped pe hp

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold
