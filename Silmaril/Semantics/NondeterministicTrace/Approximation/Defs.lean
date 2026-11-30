module

public import Silmaril.Semantics.NondeterministicTrace.Thms
public import Silmaril.Semantics.Elgot.Approximation.Defs

/-! # Pointwise outcome order for tagged traces -/

@[expose] public section

namespace Silmaril.Semantics.NondeterministicTrace.Tagged

universe u

/-- Order the existing observer by inclusion of its tagged outcomes. -/
@[instance_reducible] def outcomeOrder (W T A : Type u) : PartialOrder (Tagged W T A) :=
  PartialOrder.lift outcomes outcomes_injective

/-- Empty observations are the least computation in the outcome order. -/
@[instance_reducible] def outcomeBot (W T A : Type u) :
    let _ := outcomeOrder W T A
    OrderBot (Tagged W T A) :=
  let _ := outcomeOrder W T A
  { bot := ofOutcomes ∅
    bot_le := fun _ => Set.empty_subset _ }

end Silmaril.Semantics.NondeterministicTrace.Tagged
