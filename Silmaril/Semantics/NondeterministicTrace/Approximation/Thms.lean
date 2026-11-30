module

public import Silmaril.Semantics.NondeterministicTrace.Approximation.Defs
import Silmaril.Proofs.Semantics.NondeterministicTrace.Approximation
public import Silmaril.Semantics.Categories.Duoidal.Bridges.Kleisli.Defs

public section

namespace Silmaril.Semantics.NondeterministicTrace.Tagged

open Silmaril.Elgot.OrderedKleisli

universe u

variable {W T : Type u} [Monoid W]

theorem outcome_bind_monotone :
    let _ := outcomeOrder W T
    BindMonotone (m := Tagged W T) :=
  outcome_bind_monotone_proof

/-- The existing tagged iteration is the supremum of finite unfoldings
in the same inclusion order used by its observer. -/
theorem outcome_bottom_iteration :
    let _ := outcomeOrder W T
    let _ := outcomeBot W T
    BottomIteration (M := Tagged W T) :=
  outcome_bottom_iteration_proof

end Silmaril.Semantics.NondeterministicTrace.Tagged
